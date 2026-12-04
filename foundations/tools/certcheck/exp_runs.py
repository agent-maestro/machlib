#!/usr/bin/env python3
"""Generate L1b's run files: eml_exp_unit's contracts decided by the kernel over thermal_settle's exp words.

    python3 tools/certcheck/exp_runs.py            # (re)write MachLib/CertCheck/ExpRuns/*.lean, ExpRuns.lean, RtlCertificate.lean
    python3 tools/certcheck/exp_runs.py --check    # are the files on disk what this writes?

WHAT. The certificate names ten exp contracts over words -393250..17 (about -6.0 to 0.0003), bounds 0.52-0.547 ulp,
each the module's measured supremum rounded up to binary64 -- so the margin at the tightest word is about 1e-16 of the
bound. The words are cut into the 19 segments where the set of covering contracts is constant, each walked at the
least bound covering it (`ExpWalk.walkR`): exp enclosed at the first word by `ExpBounds` (128 squarings), then carried
word to word by one floored and one ceiled product with `exp(2^-16)`'s enclosure, every module word held to its bound.
Every enclosure in a statement is computed here exactly (Python integers mirror the Nat operations); the kernel checks
each run and that it ends at the stated enclosure. Files of 128 leaves of about 180 words; nodes by
`ExpWalk.walkR_split`. `ExpRuns.lean` chains the segments and proves the ten contracts; `RtlCertificate.lean` puts
them beside L1a's (`RecipRuns`): thermal_settle's certificate with BOTH of the RTL's modules, no module hypothesis.

Generated and ignored by git, out of the default build, as `recip_runs.py`'s (Forge RULINGS LC5).
"""
from __future__ import annotations

import argparse
import math
import pathlib
import re
import sys

FOUNDATIONS = pathlib.Path(__file__).resolve().parents[2]
OUT = FOUNDATIONS / "MachLib" / "CertCheck" / "ExpRuns"
TOP = FOUNDATIONS / "MachLib" / "CertCheck" / "ExpRuns.lean"
RTL = FOUNDATIONS / "MachLib" / "CertCheck" / "RtlCertificate.lean"
CERT = FOUNDATIONS / "MachLib" / "CertCheck" / "ThermalSettle.lean"
EXPN = FOUNDATIONS / "MachLib" / "CertCheck" / "ExpUnitN.lean"
NS = "MachLib.Real.CertCheck.ExpRuns"
LEAF_FUEL, FILE_LEAVES_LOG2, LEAF_WORDS = 3, 7, 180
M24 = 1 << 24

# ── exact mirrors of MachLib's CertCheck (Core's expLo/expHi; ExpUnitN.expN; ExpWalk) ──────────────────────────────
P, Q, WD = 1 << 1088, 65536 ** 8, 1 << 1072


def cdivBy(a: int, b: int) -> int:
    return -((-a) // b)


def expLo(z: int) -> int:
    b = P + z // Q
    if b < 0:
        return 0
    for _ in range(128):
        b = b * b // P
    return b


def expHi(z: int) -> int:
    d = P - cdivBy(z, Q)
    assert d > 0
    u = cdivBy(P * P, d)
    for _ in range(128):
        u = cdivBy(u * u, P)
    return u


CLO, CHI = expLo(WD), expHi(WD)


def tables() -> tuple[list[int], list[int]]:
    """ExpUnitN's two packed tables, read back from its source (the file the kernel reads)."""
    src = EXPN.read_text()
    t1 = int(re.search(r"def T1 : Nat := (\d+)", src).group(1))
    d2 = int(re.search(r"def D2 : Nat := (\d+)", src).group(1))
    return [(t1 >> (24 * i)) % M24 for i in range(129)], [(d2 >> (24 * i)) % M24 for i in range(64)]


T1, D2 = tables()


def expN(xin: int) -> int:
    u = xin % M24
    if u < (1 << 23):
        w = 256 if u > 256 else u % (1 << 20)
    else:
        w = 524288 if u < 16252928 else u % (1 << 20)
    a = (1 - ((w >> 19) % 2)) * 128 + ((w >> 12) % 128)
    mid, low = (w >> 6) % 64, w % 64
    t1 = T1[a] if a <= 128 else 0
    pa = (t1 * D2[mid]) % (1 << 43)
    p = (((t1 << 20) % (1 << 46)) + pa) % (1 << 46)
    qa = (((p >> 20) % (1 << 25)) * low) % (1 << 32)
    y = (p + ((qa << 4) % (1 << 47))) % (1 << 47)
    return (((y + 67108864) % (1 << 47)) >> 27) % (1 << 18)


def walk(b: int, u: int, n: int, lo: int, hi: int) -> tuple[int, int]:
    for _ in range(n):
        r = expN(u)
        e = r * WD
        if not (r < 131072 and e <= lo + b and hi <= e + b):
            raise SystemExit(f"word pattern {u} misses its bound {b}: a STOP (the contract does not hold there)")
        u, lo, hi = (u + 1) % M24, (lo * CLO) >> 1088, (hi * CHI + P - 1) >> 1088
    return lo, hi


def walkR(b: int, f: int, u: int, n: int, lo: int, hi: int, nodes: list | None = None, depth: int = 0) -> tuple[int, int]:
    """walkR's value; with `nodes`, every node (depth, f, u, n, lo, hi, lo', hi') in order."""
    if f == 0:
        out = walk(b, u, n, lo, hi)
    else:
        m = walkR(b, f - 1, u, n // 2, lo, hi, nodes, depth + 1)
        out = walkR(b, f - 1, (u + n // 2) % M24, n - n // 2, m[0], m[1], nodes, depth + 1)
    if nodes is not None:
        nodes.append((depth, f, u, n, lo, hi, out[0], out[1]))
    return out


# ── the contracts and segments ─────────────────────────────────────────────────────────────────────────────────────
def contracts() -> list[tuple[int, int, int]]:
    s = CERT.read_text()
    return sorted(set((int(a), int(b), int(c)) for a, b, c in re.findall(r"expC := ⟨(-?\d+), (-?\d+), (\d+)⟩", s)))


def segments(cs: list[tuple[int, int, int]]) -> list[tuple[int, int, int]]:
    cuts = sorted(set([c[0] for c in cs] + [c[1] + 1 for c in cs]))
    segs = []
    for a, z in zip(cuts, cuts[1:]):
        cover = [b for lo, hi, b in cs if lo <= a and z - 1 <= hi]
        assert cover, f"a gap in the contracts at {a}"
        segs.append((a, z - a, min(cover)))
    return segs


def stmt(b: int, f: int, u: int, n: int, lo: int, hi: int, lo2: int, hi2: int) -> str:
    return f"ExpWalk.walkR {b} {f} {u} {n} {lo} {hi} = some ({lo2}, {hi2})"


def generate() -> dict[pathlib.Path, str]:
    cs = contracts()
    segs = segments(cs)
    files: dict[pathlib.Path, str] = {}
    w0 = segs[0][0]
    lo, hi = expLo(w0 * WD), expHi(w0 * WD)
    start = (lo, hi)
    seg_info = []
    for si, (a, n, b) in enumerate(segs):
        total = max(LEAF_FUEL, math.ceil(math.log2(max(n / LEAF_WORDS, 1))) + LEAF_FUEL)
        file_depth = max(0, total - LEAF_FUEL - FILE_LEAVES_LOG2)
        nodes: list = []
        u = a % M24
        end = walkR(b, total, u, n, lo, hi, nodes)
        by_depth: dict[int, list] = {}
        for nd in nodes:
            by_depth.setdefault(nd[0], []).append(nd)
        for d in by_depth:
            by_depth[d].sort(key=lambda nd: (nd[2] - u) % M24)
        roots = by_depth[file_depth]
        for fi, root in enumerate(roots):
            # the subtree of this root: nodes at depth >= file_depth whose words lie inside root's run
            lines = ["import MachLib.CertCheck.ExpWalk", "",
                     f"/-! L1b run segment {si}, file {fi} (generated by tools/certcheck/exp_runs.py; do not edit). -/",
                     "", f"namespace {NS}.S{si:02d}_{fi:03d}", "open MachLib.Real.CertCheck", ""]
            r_off = (root[2] - u) % M24
            levels = []
            for d in range(file_depth, total + 1 - LEAF_FUEL):
                lv = [nd for nd in by_depth.get(d, []) if r_off <= (nd[2] - u) % M24 < r_off + root[3]]
                levels.append(lv)
            for i, nd in enumerate(levels[-1]):
                lines.append(f"theorem l{i} : {stmt(b, *nd[1:])} := by decide +kernel")
            for dl in range(len(levels) - 2, -1, -1):
                below = "l" if dl == len(levels) - 2 else f"n{dl + 1}_"
                for i, nd in enumerate(levels[dl]):
                    name = "root" if dl == 0 else f"n{dl}_{i}"
                    lines.append(f"theorem {name} : {stmt(b, *nd[1:])} := ExpWalk.walkR_split {below}{2 * i} {below}{2 * i + 1}")
            if len(levels) == 1:
                lines.append(f"theorem root : {stmt(b, *levels[0][0][1:])} := l0")
            lines += ["", f"end {NS}.S{si:02d}_{fi:03d}", ""]
            files[OUT / f"S{si:02d}_{fi:03d}.lean"] = "\n".join(lines)
        top_nodes = {d: by_depth[d] for d in range(0, file_depth)}
        seg_info.append((si, a, n, b, total, file_depth, len(roots), top_nodes, (lo, hi), end))
        lo, hi = end
    files[TOP] = top_file(cs, segs, seg_info, w0, start)
    files[RTL] = RTL_TEXT
    return files


def top_file(cs, segs, seg_info, w0, start) -> str:
    imports = [f"import MachLib.CertCheck.ExpRuns.S{si:02d}_{fi:03d}" for si, *_r in seg_info
               for fi in range(seg_info[si][6])]
    out = ["import MachLib.CertCheck.ExpWalkSound", "import MachLib.CertCheck.ThermalSettle", *imports, "",
           "/-! L1b: the exp runs chained and the exp contracts proved (generated by tools/certcheck/exp_runs.py). -/",
           "", f"namespace {NS}", "open MachLib.Real.CertCheck", ""]
    lo0, hi0 = start
    out.append(f"theorem start_lo : expLo (({w0} : Int) * Wd) = (({lo0} : Nat) : Int) := by decide +kernel")
    out.append(f"theorem start_hi : expHi (({w0} : Int) * Wd) = some (({hi0} : Nat) : Int) := by decide +kernel")
    out.append(f"theorem enc0 : Encl {lo0} {hi0} (exp (mant ({w0} : Int))) := encl_of start_lo start_hi")
    for (si, a, n, b, total, fd, nroots, top_nodes, (lo, hi), (lo2, hi2)) in seg_info:
        # assemble the segment root from the file roots
        for d in range(fd - 1, -1, -1):
            for i, nd in enumerate(top_nodes[d]):
                kids = [f"S{si:02d}_{2 * i + k:03d}.root" if d == fd - 1 else f"S{si:02d}_n{d + 1}_{2 * i + k}" for k in (0, 1)]
                name = f"S{si:02d}_all" if d == 0 else f"S{si:02d}_n{d}_{i}"
                out.append(f"theorem {name} : {stmt(b, *nd[1:])} := ExpWalk.walkR_split {kids[0]} {kids[1]}")
        root = f"S{si:02d}_all" if fd > 0 else f"S{si:02d}_000.root"
        u = a % M24
        nxt = a + n
        seg = f"seg_step (w := ({a} : Int)) (u := {u}) (by decide) {root} enc{si}"
        out.append(f"theorem enc{si + 1} : Encl {lo2} {hi2} (exp (mant ({nxt} : Int))) := by")
        out.append(f"  have h := ({seg}).2; rwa [show ({a} : Int) + (({n} : Nat) : Int) = {nxt} by decide] at h")
        out.append(f"theorem good{si} (w : Int) (h1 : ({a} : Int) ≤ w) (h2 : w < {nxt}) :")
        out.append(f"    abs (mant (expR w) - exp (mant w)) ≤ sc (({b} : Nat) : Int) := by")
        out.append(f"  have h := ({seg}).1 (w - {a}).toNat (by omega)")
        out.append(f"  rwa [show ({a} : Int) + (((w - {a}).toNat : Nat) : Int) = w by omega] at h")
    # the ten contracts
    names = []
    for ci, (clo, chi, cb) in enumerate(cs):
        inside = [(si, a, n, b) for si, (a, n, b) in enumerate(segs) if clo <= a and a + n - 1 <= chi]
        assert inside[0][1] == clo and inside[-1][1] + inside[-1][2] - 1 == chi
        out.append(f"theorem meets{ci} : ExpMeets expR ⟨{clo}, {chi}, {cb}⟩ := by")
        out.append("  intro w h1 h2")
        out.append("  simp only at h1 h2")
        for j, (si, a, n, b) in enumerate(inside):
            last = j == len(inside) - 1
            if not last:
                out.append(f"  by_cases hs{j} : w < {a + n}")
                out.append(f"  · exact le_trans (good{si} w (by omega) hs{j}) (sc_le (by decide +kernel))")
            else:
                out.append(f"  exact le_trans (good{si} w (by omega) (by omega)) (sc_le (by decide +kernel))")
        names.append((ci, clo, chi, cb))
    out.append("")
    out.append("/-- A contract is one of the ten. -/")
    out.append("def isExp (C : Contract) : Bool :=")
    out.append("  " + " ||\n  ".join(f"(C.wlo == {clo} && C.whi == {chi} && C.bound == {cb})" for _, clo, chi, cb in names))
    out.append("")
    out.append("theorem ts_exps : ThermalSettle.ts.all (fun q => isExp q.1.expC) = true := by decide +kernel")
    out.append("")
    out.append("theorem meets_of {C : Contract} (h : isExp C = true) : ExpMeets expR C := by")
    out.append("  rcases C with ⟨lo, hi, b⟩")
    out.append("  simp only [isExp, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h")
    pat = "⟨⟨rfl, rfl⟩, rfl⟩"
    p = pat
    for _ in range(len(names) - 1):
        p = f"({p} | {pat})"
    out.append(f"  rcases h with {p}")
    for ci, *_r in names:
        out.append(f"  · exact meets{ci}")
    out += ["", f"end {NS}", ""]
    return "\n".join(out)


RTL_TEXT = """import MachLib.CertCheck.ExpRuns
import MachLib.CertCheck.RecipRuns

/-! thermal_settle's certificate with the RTL's own modules (generated by tools/certcheck/exp_runs.py). -/

namespace MachLib.Real.CertCheck.RtlCertificate
open MachLib.Real.CertCheck

/-- **thermal_settle's error bound for the RTL's modules** (Forge's LEAN_CHECKER_PLAN L1): the certificate with
`E := expR` and `R := recipR` -- Forge's `eml_exp_unit` and `eml_reciprocal`, each its C twin transcribed -- and every
module contract DISCHARGED by the kernel over every word it names. No module hypothesis remains. What ties `expR` and
`recipR` to the RTL is testing (each twin equals its module on every word under Verilator; each transcription equals
its twin on every contract word), as `ExpUnitN` and `RecipN` say. -/
theorem thermal_settle_certificate_rtl {x : Nat → Int} (hx : InBox ThermalSettle.fullBox x) :
    abs (mant (tsModel expR recipR (x 0) (x 1) (x 2)) - mant (x 0) * MachLib.Real.exp ((-mant (x 1)) / mant (x 2)))
        ≤ sc ThermalSettle.B ∧
      InQ ((-(x 1)) * recipR (x 2) / 65536) ∧ InQ (expR ((-(x 1)) * recipR (x 2) / 65536)) ∧
      InQ (tsModel expR recipR (x 0) (x 1) (x 2)) :=
  RecipRuns.thermal_settle_certificate_rtl_recip
    (fun q hq => ExpRuns.meets_of (List.all_eq_true.mp ExpRuns.ts_exps q hq)) hx

end MachLib.Real.CertCheck.RtlCertificate
"""


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--check", action="store_true")
    a = ap.parse_args(argv)
    files = generate()
    if a.check:
        bad = [p for p, t in files.items() if not p.is_file() or p.read_text() != t]
        extra = sorted(set(OUT.glob("*.lean")) - set(files))
        for p in bad + extra:
            print(f"STALE {p.relative_to(FOUNDATIONS)}")
        return 1 if bad or extra else 0
    OUT.mkdir(parents=True, exist_ok=True)
    for p in OUT.glob("*.lean"):
        p.unlink()
    for p, t in files.items():
        p.write_text(t)
    print(f"wrote {len(files)} files ({len(files) - 2} runs + ExpRuns.lean + RtlCertificate.lean)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
