<!-- Provenance: an independent agent's review (2026-11-29) of kaiser_speissegger_route_2026_11_16.md against the
     paper's PDF (arXiv:1708.04496 v4; Trans. AMS 371 (2019) 5203-5246). Read-only on the corpus; nothing compiled.
     The main session spot-checked Prop. 2.8 (p. 14), Lemma 2.13 and the growth-sharpness example. The obligations
     ledger does NOT move on this document: any Lean axiom it outlines needs the owner's approval. -->

# Review of `exploration/kaiser_speissegger_route_2026_11_16.md` against the paper

Reviewer: subagent, 2026-11-28. Read-only. No lake, lean, build, commit or edit.

Materials:
- [KS] T. Kaiser, P. Speissegger, *Analytic continuation of log-exp-analytic germs*, arXiv:1708.04496v4
  (19 Oct 2018), the PDF at `~/Desktop/Kaiser–Speissegger.pdf`, 55 pages. The printed page numbers
  match the PDF page indices, and every page number below is one of them.
  Published as *Analytic continuations of log-exp-analytic germs*, Trans. Amer. Math. Soc. 371
  (2019), no. 7, 5203–5246, DOI 10.1090/tran/7748. I confirmed this with one web search on the arXiv
  identifier. I did **not** check whether the published numbering matches v4.
- The note: `origin/master:exploration/kaiser_speissegger_route_2026_11_16.md`.
- The problem: `origin/master:exploration/germ_approach_problem_statement_2026_09_23.md`, all of it;
  `origin/master:EmlGermApproachResearch.md` §§1–4.
- The obligations: the ledger at the end of `foundations/MachLib/EMLDepthTameness.lean`, plus the
  Lean statements of `TowerLowerBound` and `TowerReducesToSign` (`EMLCertifiedSynthesis.lean:639,667`),
  `DecayFloor` (`EMLDecayFloor.lean:60`), `GrowthEnvelope` (`EMLDecayFloorIsGrowth.lean:376`),
  `EmlGermApproach` (`EMLGermApproach.lean:92`), `HeightModel` and `LeadingMonomialFloor`
  (`EMLHeightInterface.lean`), and `ehTree` (`EMLHeightVsDepth.lean:58`).

What I read in [KS]: pp. 1–3 (Introduction); pp. 7–20, all of §2, **proofs included**: the
construction (E1)–(E4) and its proofs on pp. 8–12, Remarks 2.2, Lemmas 2.3, 2.4, 2.6, 2.9, 2.10,
2.13 and 2.15, Corollaries 2.5, 2.7, 2.11, 2.16 and 2.17, Propositions 2.8, 2.12, 2.14 and 2.18;
p. 26 (§4, Facts 4.1 and the extension of level); pp. 54–55 (bibliography). §§3 and 5–9 are about
complex and 𝕃-analytic continuation. None of the reasoning below uses them, so I did not read them.

---

## 0. Verdicts in one table

| obligation | verdict | height obtained | decisive reason |
|---|---|---|---|
| `TowerLowerBound` | **FOLLOWS** | exact (`d(Tₙ) = n`) | `eh(⟦u⟧) ≤ depth u` and `eh(Tₙ) = n` (§§3, 5) |
| `TowerReducesToSign` | **FOLLOWS** (trivially) | — | it is `SignHardCase → TowerLowerBound`, and the consequent follows |
| `DecayFloor` | **FOLLOWS** | `k = j` | `1/⟦t⟧ ∈ 𝓗_{≤j}` (a field), and level ≤ eh gives `1/⟦t⟧ ≤ T_{j+1}` |
| `GrowthEnvelope` | **FOLLOWS** | `k = j + 1`, **sharp** for `j ≥ 1` | level ≤ eh ≤ depth; witness `⟨T_{j−1}, c⟩`, `0<c<1` |
| `EmlGermApproach` | **FOLLOWS** | `k = j + 1` | the gap lies in `𝓗_{≤j+1}`, then as for decay |

All five are "follows **on paper, conditional on** [KS] §2 (refereed, Trans. AMS 2019), on the
o-minimality of `ℝ_an,exp` (van den Dries–Macintyre–Marker 1994, van den Dries–Miller 1994), and on
Marker–Miller levels (1997). For the level step there is an alternative route through [KS]'s own
estimates (E1) and (E3)." I found **no mathematical gap**. The ASSEMBLED step is valid, and §4 gives
two independent derivations of it from [KS]. The gaps I did find are in the *write-up* (§6): a wrong
reference, a loose paraphrase, an uncited fact, and one unsupported speculation. None of them changes
a verdict.

"The sharp height is not settled": **right for `DecayFloor` and `EmlGermApproach`**, but **wrong as a
blanket statement**. For `GrowthEnvelope` the route plus a one-line witness *does* settle the sharp
height at exactly `j + 1` for `j ≥ 1` (and `0` at `j = 0`); see §7.

Confidence that the reading is correct, given [KS] §2: high, about 90%. The residual risk lies in
claims [KS] leaves "to the reader" (§5), not in the assembly. Confidence that [KS] §2 itself is
correct: what a refereed Trans. AMS paper earns. The facts used are also the standard structure of
LE-series (exponential-height filtration by fields); that last point is my recollection, not checked.

---

## 1. The paper's setting, and whether EML germs live in it

`𝓗` is the set of germs at `+∞` of unary functions definable in `ℝ_an,exp` (p. 7, §2, first
paragraph). Germs are compared inside `𝒞`, the ring of germs of continuous functions (p. 7). `𝓗` is
a Hardy field because `ℝ_an,exp` is o-minimal ([10], [12], p. 1).

- **Definability.** `⟦t⟧` is built from real constants, `x`, `exp`, subtraction and
  `L(y) = (y > 0 ∧ exp z = y) ? z : 0`. That is first-order definable in `ℝ_exp ⊆ ℝ_an,exp`, with the
  leaf constants as parameters. Definability with parameters is the convention, and [KS] uses
  arbitrary real coefficients already in `𝓔₀` (p. 9). So the germ of every `⟦t⟧` lies in `𝓗`. **✓**
- **Real, not complex.** §2 is entirely real. The complex and 𝕃 machinery of §§3–9 is never used. **✓**
- **No polynomial boundedness** is assumed anywhere in §2. (`ℝ_an,exp` is not polynomially bounded,
  and §2 is built to handle that.) **✓**
- **Hardy-field facts used:** every germ has a limit in `ℝ ∪ {±∞}`, so it is bounded or large; every
  germ has eventually constant sign; any two germs are eventually comparable. All three hold in `𝓗`
  by o-minimality. **✓**
- **The paper's notion of "germ of a continuous function"**: `L` is discontinuous at `0`, but on a ray
  the sign of each argument has stabilised, so each `⟦t⟧` is eventually continuous. **✓**

**Values of `eh`.** On `𝓔` the height takes values in `ℕ ∪ {−∞}` (p. 8). It extends to `𝓗` by
`eh(g ∘ log_k) := eh(g) − k` (p. 18), so on `𝓗` it takes values in `ℤ ∪ {−∞}`; Cor. 2.17, p. 19,
indexes by `ℤ ∪ {−∞}`. For example `eh(log x) = −1`. The note never says this, and it matters in
exactly one place (§3, the subtraction step). Constants have `eh = −∞`, because `𝓔_{−∞} = ℝ` (p. 9).
`eh(x) = 0`, because `x ∈ 𝓟𝓜₀ ⊆ 𝓔₀` and `x ∉ ℝ`.

---

## 2. Every citation in the note, checked against the PDF

| note says | [KS] location | exact statement and hypotheses | match? |
|---|---|---|---|
| definition of `eh`: least `k` with `f ∈ 𝓔_k`; constants `−∞`; `eh(x)=0` | p. 12, after (E4)ₙ: `eh(f) := min{k : f ∈ 𝓔_k}`; p. 9, case `n = −∞`: `𝓔_{−∞} = ℝ` | as stated | ✓ |
| Lemma 2.3(2): `f ∈ 𝓔ₙ` small, `P` convergent ⇒ `P∘f ∈ 𝓔ₙ` | p. 13 | "Let `f ∈ 𝓔ₙ` be small. (2) Let `T` be a single indeterminate and `P ∈ ℝ{T}`. Then `P∘f ∈ 𝓔ₙ`." Proof on pp. 13–14: part (1) writes `f = G(m₁,…,m_k)`, `G(0)=0`; part (2) is composition of convergent series. | ✓ |
| Cor. 2.5: each `𝓔ₙ` is a differential subfield of `𝓗` | p. 14 | as stated; the proof uses Remark 2.2(3) and the geometric series | ✓ |
| Prop. 2.8: `f ∈ 𝓔` large ⇒ `eh(exp∘f) = eh(f)` if `level(f) < eh(f)`, `eh(f)+1` if `level(f) = eh(f)` | p. 15 (statement), pp. 15–16 (proof) | also: `exp∘f = m·g`, `m ∈ 𝓜_{level(f)+1} ∖ 𝓜_{level(f)}`, `g ∈ 𝓔_{eh(f)}` bounded | ✓, but see the caveat in §5 on `level` for `f → −∞` |
| Lemma 2.13: `f ∈ 𝓔ₙ`, `f > 0` ⇒ `log∘f ∈ 𝓔ₙ₊₁ ∘ log` | p. 17 (statement), pp. 17–18 (proof) | as stated | ✓; one sentence of the proof is imprecise and the conclusion stands (§5) |
| Prop. 2.14: `𝓗 = ⋃ₖ 𝓔 ∘ logₖ`; a large `f` of level `k − l` satisfies `exp_k(x^{1/ν})∘log_l ≤ \|f\| ≤ exp_k(x^ν)∘log_l` | p. 18 | "We have `𝓗 = ⋃_{k∈ℕ} 𝓔∘log_k`; in particular, for large `f ∈ 𝓗`, **there exist** `k, l, ν ∈ ℕ` such that `level(f) = k − l` and `exp_k(x^ν)∘log_l ≥ \|f\| ≥ exp_k(x^{1/ν})∘log_l`." The equality rests on **[10, Corollary 4.7]**; the estimates come from (E4). | ≈. The note reads it as holding for *any* `k, l` with `k − l = level`; the paper says *some* `k, l`. The use is unaffected (§3, Lemma C). |
| Lemma 2.15 and def.: `eh(g∘log_k) := eh(g) − k` is well defined | p. 18 | `g₁∘log_{k₁} = g₂∘log_{k₂}`, `k₁ ≤ k₂` ⇒ `eh(g₂) = eh(g₁) + k₂ − k₁`; the proof is Cor. 2.11(1) | ✓ |
| Cor. 2.16(1): `eh(f∘exp) = eh(f)+1`, `eh(f∘log) = eh(f)−1` | p. 18 | for `f ∈ 𝓗` | ✓ |
| Cor. 2.16(2): `f` infinitely increasing ⇒ `level(f) = eh(lm f) ≤ eh(f)` | p. 18 (statement), p. 19 (proof via (2.1), p. 12) | for `f ∈ 𝓗` infinitely increasing | ✓ |
| Cor. 2.16(3): `𝓗_{≤k}` is a differential subfield | p. 18 (statement), p. 19 (proof) | **for `k ∈ ℕ`**. The printed proof only checks closure under `′` and then says "follows from Cor. 2.5". Field closure needs a common `log_j`; I supply it in §5 and it holds. | ✓ |
| Introduction: `x + e^{−x}` has level `0` and height `1` | p. 2, Remark | "`level(x + e^{−x}) = 0 ≠ 1 = eh(x + e^{−x})`" | ✓ |
| Introduction says `exp` of a bounded germ keeps its height | p. 2 | "roughly speaking, if `f` is unbounded, then `eh(exp∘f) = eh(f)+1`, while if `f` is bounded, then `eh(exp∘f) = eh(f)`" | ✓. The "unbounded ⇒ +1" half is false as stated (Prop. 2.8: only when `level = eh`); the note uses only "≤". |
| recentring as in the proof of Prop. 2.12(i) | p. 17 | "after replacing `p` by its convergent Taylor series at the point `(f₁(∞),…,f_k(∞))` … we may assume `f₁,…,f_k` are small. The claim now follows from Lemma 2.3(2)." The same move appears in the proof of Prop. 2.8, p. 16: "`E` is the Taylor expansion of `exp` at `f_{−∞}`". | ✓ |
| Sources: "[vdDMM] *Logarithmic-exponential series*, APAL 111 (2001). [KS] Prop. 2.14 uses its Cor. 4.7." | p. 18 cites **[10, Corollary 4.7]**; bibliography p. 55 | **[10]** is van den Dries, Macintyre, Marker, *The elementary theory of restricted analytic fields with exponentiation*, Ann. of Math. (2) **140** (1994), 183–205. The LE-series paper (APAL 111, 2001) is **[11]**. | **✗, citation error in the note.** p. 7: "One of the main results of [10] is that every function definable in `ℝ_an,exp` is piecewise given by `𝓛_an,exp,log`-terms." That is the Cor. 4.7 being used. |
| [MM] Marker–Miller, *Levelled o-minimal structures* (1997) | [5], p. 55: Rev. Mat. Univ. Complut. Madrid 10 (1997) 241–249 | Facts 4.1, p. 26 | ✓ |
| step "Tower": `n = level(Tₙ)` | not cited by the note | Facts 4.1(1),(3), p. 26 (`level(exp) = 1`, `level(f∘g) = level f + level g`, citing [5]); or Remark 2.2(1), p. 12 (`level(m) = eh(m)` for `m ∈ 𝓜`) together with `Tₙ ∈ 𝓟𝓜ₙ` | uncited but true; it sits in §4 of [KS], outside the §2 the note says was read |

---

## 3. The induction `eh(⟦t⟧) ≤ ehTree t ≤ depth t`, written out

Write `a = ⟦A⟧`, `b = ⟦B⟧` and `g = ⟦⟨A,B⟩⟧ = exp∘a − L∘b`, all as germs in `𝓗`.

**Lemma A (exp).** For `a ∈ 𝓗`: `eh(exp∘a) ≤ eh(a) + 1`, and `eh(exp∘a) ≤ eh(a)` when `a` is bounded.
Here `−∞ + 1 = −∞`.

*Proof.* Write `a = h∘log_k` with `h ∈ 𝓔` (Prop. 2.14; for EML germs see the remark after Lemma D).
Then `exp∘a = (exp∘h)∘log_k`. Once `exp∘h ∈ 𝓔` is known, the definition on p. 18 gives
`eh(exp∘a) = eh(exp∘h) − k`. So it suffices to prove the two bounds for `h ∈ 𝓔`, with `n = eh(h)`.

- `h` constant: `exp∘h` is constant. ✓
- `h` large and `→ +∞`: Prop. 2.8 gives `exp∘h ∈ 𝓔` with `eh ≤ n + 1`, because `level(h) ≤ eh(h)`.
- `h → −∞`: `level` is not defined for such `h` in §2. Either apply Prop. 2.8 to `−h` and use
  `exp∘h = 1/(exp∘(−h))` with Cor. 2.5 (`𝓔_{n+1}` is a field), or read the first paragraph of the proof
  of Prop. 2.8 (pp. 15–16). That paragraph never uses `level`: `exp∘h = m·g` with
  `m = exp∘(h₀^∞ + … + hₙ^∞) ∈ ∏_{i≤n} 𝓟𝓜_{i+1} ⊆ 𝓜_{n+1}` and `g ∈ 𝓔ₙ`, so `exp∘h ∈ 𝓔_{n+1}`. ✓
- `h` bounded: this is the ASSEMBLED step, §4.

**Lemma B (L).** For `b ∈ 𝓗`: `eh(L∘b) ≤ eh(b)`.

*Proof.* `b` has eventually constant sign. If `b ≤ 0` eventually, then `L∘b = 0` and `eh = −∞`.
Otherwise `b = h∘log_k` with `h ∈ 𝓔ₙ`, `n = eh(h)`, and `h > 0`. Lemma 2.13 gives
`log∘h = u∘log` with `u ∈ 𝓔_{n+1}`. So `L∘b = log∘b = u∘log_{k+1}` and
`eh(L∘b) = eh(u) − k − 1 ≤ n − k = eh(b)`. ✓ (Cor. 2.16(1) is not even needed.)

**Lemma C (subtraction).** If `K ∈ ℕ` and `eh(u), eh(v) ≤ K`, then `eh(u − v) ≤ K` (Cor. 2.16(3)).
This is where the `ℤ ∪ {−∞}` values matter. The field is stated for `K ∈ ℕ`, and at an `eml` node
the bound used is `K = max(ehTree A + 1, ehTree B) ≥ 1`, or `K = depth ≥ 1`. Both are natural
numbers, so the restriction costs nothing.

**Induction.** Leaves: `eh(c) = −∞ ≤ 0` and `eh(x) = 0`. At a node, Lemma A gives
`eh(exp∘a) ≤ ehTree A + 1` and Lemma B gives `eh(L∘b) ≤ ehTree B`. Both are at most
`K := max(ehTree A + 1, ehTree B) = ehTree ⟨A,B⟩ ∈ ℕ`, and Lemma C closes the step. Hence
**`eh(⟦t⟧) ≤ ehTree t ≤ depth t`** (`ehTree_le_depth` is already proved in MachLib). The note's
statement of this is right.

**Remark: [10, Cor. 4.7] can be dropped for EML germs.** The same induction proves that every EML
germ lies in `⋃ₖ 𝓔∘logₖ`. Constants and `x` lie in `𝓔₀`. `exp` is covered by Lemma A's proof.
`log` is covered by Lemma 2.13. Differences are covered by moving to a common `log_j` with
Cor. 2.11(1). So the equality half of Prop. 2.14, the only place [10, Cor. 4.7] enters, is never
needed. What remains needed from outside [KS] is the Hardy-field property: o-minimality of `ℝ_an,exp`.

**Lemma D (field `𝓗_{≤K}`, the proof [KS] omits).** Let `f₁ = g₁∘log_{j₁}` and `f₂ = g₂∘log_{j₂}`
with `j₁ ≤ j₂`. Then `f₁ = (g₁∘exp_{j₂−j₁})∘log_{j₂}`, and Cor. 2.11(1) gives
`eh(g₁∘exp_{j₂−j₁}) = eh(g₁) + j₂ − j₁` (here `exp_r ∈ 𝓟𝓔_r^∞` by Lemma 2.10). If both `fᵢ` have
`eh ≤ K`, both representatives lie in `𝓔_{K+j₂}`, a field (Cor. 2.5). So `f₁ ± f₂`, `f₁f₂` and `1/f₁`
all have `eh ≤ K`. ✓

---

## 4. The ASSEMBLED step: valid, with two independent derivations

**Claim.** If `a ∈ 𝓗` is bounded, then `eh(exp∘a) ≤ eh(a)`.

**Derivation 1 (the note's).** Write `a = h∘log_k`, `h ∈ 𝓔`. Then `h` is bounded too (composition
with `log_k → ∞` preserves limits), so `h → c ∈ ℝ` because `𝓗` is a Hardy field. If `eh(h) = −∞`,
then `h ≡ c` and the claim is trivial. Otherwise let `n = eh(h) ∈ ℕ`. Then `h − c ∈ 𝓔ₙ`, because
`𝓔ₙ ⊇ 𝓔_{−∞} = ℝ` by (E3)ₙ (p. 9) and `𝓔ₙ` is an algebra; and `h − c` is small. Take
`P(T) = e^c·Σ Tⁱ/i! ∈ ℝ{T}`, which is convergent with infinite radius. Lemma 2.3(2) gives
`exp∘h = P∘(h − c) ∈ 𝓔ₙ`. So `eh(exp∘a) = eh(exp∘h) − k ≤ n − k = eh(a)`. ✓

**Derivation 2 (the proof of Prop. 2.8 read for bounded `f`).** Decompose
`h = h_{−∞} + Σᵢ (hᵢ^∞ + hᵢ⁰)` (Lemma 2.6, Cor. 2.7, pp. 14–15). A bounded `h` has every principal
monomial `≼ lm(h) ≼ 1`, so every `hᵢ^∞ = 0`. Then the first paragraph of the proof (p. 16) gives
`m = 1` and `exp∘h = g = E∘(h₀⁰ + … + hₙ⁰) ∈ 𝓔ₙ`, using Lemma 2.3(2). ✓

The Introduction (p. 2) states the conclusion in words, and both derivations use only results proved
in §2. **The ASSEMBLED step is a valid consequence of [KS].** Nothing is missing.

---

## 5. Hidden assumptions and soft spots in [KS] §2, and whether they bite

1. **o-minimality of `ℝ_an,exp`** (so that `𝓗` is a Hardy field): needed. It is classical ([10], [12]).
   EML germs satisfy the definability hypothesis (§1).
2. **Marker–Miller levels** ([5]; Facts 4.1, p. 26): needed for Cor. 2.16(2) and for `level(Tₙ) = n`.
   They can be bypassed (Lemma E below).
3. **[10, Cor. 4.7]**: needed by Prop. 2.14 in general, but avoidable for EML germs (§3, remark).
4. **"Left to the reader"** claims used in the chain:
   - `eh(f) = max{eh(m) : m ∈ 𝓜(f)}` (p. 12), used in (2.1);
   - the closure properties in (E4)ₙ other than multiplication (p. 12);
   - the `𝓟𝓔_n^0` algebra claim (p. 15);
   - the field part of Cor. 2.16(3), which I supplied as Lemma D.

   Each is routine and I see no problem with any of them, but a formaliser must fill them in.
5. **`level(f)` for `f → −∞` in Prop. 2.8 and Prop. 2.14.** §2 defines `level` only on `𝓘` (Lemma 2.6,
   p. 14), and §4 extends it only to `𝓗^{>0}` (p. 26). For large negative `f` the statements must be
   read as `level(−f)`. This does not bite: Lemma A's third case avoids it.
6. **Proof of Lemma 2.13, p. 18:** "If `n > 0`, then by definition `m = exp∘h` for some `h ∈ 𝓔_{n−1}`."
   This is imprecise: `m ∈ 𝓜ₙ` may carry a factor `x^k ∈ 𝓟𝓜₀`, as in `m = x·eˣ`, and `x^k` is not
   `exp` of anything in `𝓔`. The fix is one line:
   `log∘m = k·log x + Σ_{i≥1} hᵢ = (kx + Σ hᵢ∘exp)∘log`, with `hᵢ∘exp ∈ 𝓔ᵢ ⊆ 𝓔ₙ` by Cor. 2.11(1).
   So `log∘m ∈ 𝓔ₙ∘log ⊆ 𝓔_{n+1}∘log`, and the lemma holds as stated.
7. **Field of definition:** arbitrary real parameters are allowed (`𝓔₀` has real coefficients). EML
   leaves are arbitrary reals. ✓
8. **Uniqueness in (E3)ₙ** is asserted but its proof (pp. 11–12) shows existence and `f ≍ m₀`. The
   upper-bound chain never uses uniqueness. Well-definedness of `eh` on `𝓗` (Lemma 2.15) does, through
   Lemma 2.10. Only the tower lower bound needs that, and Lemma E avoids it.

**Lemma E (level → tower; two proofs).** If `f ∈ 𝓗_{≤k}` and `f > 0`, then `f ≤ T_{k+1}` eventually.

- *Via levels:* if `f` is bounded the claim is trivial. Otherwise `f ∈ 𝓘` and
  `level(f) ≤ eh(f) ≤ k` (Cor. 2.16(2)). If `f > T_{k+1}` eventually (germs are comparable), Facts
  4.1(2) gives `k + 1 = level(T_{k+1}) ≤ level(f) ≤ k`, a contradiction.
- *Via Prop. 2.14's estimate:* `|f| ≤ exp_{k'}((log_l x)^ν)` with `level(f) = k' − l ≤ k`. If
  `k' ≥ l`: since `y^ν ≤ e^y` eventually, `exp_l((log_l x)^ν) ≤ exp_{l+1}(log_l x) = eˣ`, so applying
  `exp_{k'−l}` gives `|f| ≤ exp_{k'−l+1}(x) ≤ T_{k+1}`. If `k' < l`: `(log_l x)^ν ≤ log_{l−1} x`
  eventually, so `|f| ≤ log_{l−1−k'} x ≤ x`.
- *Without levels:* from (E1), (E3) and Remark 2.2(3) directly: `f ≍ lm(f) ∈ 𝓜_{eh}` and pure
  monomials of height `i` are `≤ exp_i(x^ν)`.

This lemma is the floor. With `1/f ∈ 𝓗_{≤k}` (Lemma D) it gives `f ≥ 1/T_{k+1} = exp(−T_k)`.

The note's sentence "By Prop. 2.14, an infinitely increasing germ of level ≤ j is eventually below
`T_{j+1}`" is right, but the short calculation above is not in the paper.

---

## 6. Consequences, and the precise Lean statements

**`GrowthEnvelope`** (`∀ j ∃ k ∀ t X₀, depth ≤ j → 1 ≤ X₀ → ∃ X₁ ≥ X₀, ∀ x ≥ X₁, t.eval x ≤ towerFn k x`).
By §3, `eh(⟦t⟧) ≤ j`. If `⟦t⟧` is bounded above, the claim is trivial since `T_{j+1} → ∞`. Otherwise
Lemma E applies. So `k = j + 1` works. **FOLLOWS.**

**`DecayFloor`.** `⟦t⟧ > 0` on a ray, so the germ is positive, `1/⟦t⟧ ∈ 𝓗_{≤j}` (Lemma D),
`1/⟦t⟧ ≤ T_{j+1}` (Lemma E), and `⟦t⟧ ≥ exp(−T_j)`. So `k = j` works. **FOLLOWS.**

**`EmlGermApproach`.** The gap `G = exp∘a − c` has `eh(exp∘a) ≤ j + 1` (Lemma A) and `eh(c) ≤ j`.
So `G ∈ 𝓗_{≤j+1}` (Lemma D), `G > 0`, `1/G ≤ T_{j+2}`, and `G ≥ exp(−T_{j+1})`. So `k = j + 1`
works. **FOLLOWS.**

**`TowerLowerBound`** (`∀ n u, u.depth < n → Meets (towerSpec n) u → False`). `Meets` with
`dom = fun _ => True` means `u.eval = towerFn n` at every real, so the germs agree. Then
`n = level(Tₙ) ≤ eh(Tₙ) = eh(⟦u⟧) ≤ depth u < n`. **FOLLOWS.**

A proof that avoids levels and the well-definedness of `eh`: `Tₙ ∈ 𝓗_{≤n−1}` would put
`Tₙ + 1 ∈ 𝓗_{≤n−1}` (Lemma D), and Lemma E would then give `Tₙ + 1 ≤ Tₙ` eventually, which is false.
This second proof matters for the Lean outline in §8: there the tower bound costs no axiom of its own.

**`TowerReducesToSign`** is `SignHardCase → TowerLowerBound`, so it follows from `TowerLowerBound`
directly. MachLib already proves it equivalent to `TowerLowerBound` (`EMLTowerAfterSign.lean:57`).
**FOLLOWS.**

**Cross-checks against the corpus.**
- No contradiction with the proved lower bound: `deepDecay m` has depth `m+4` and needs height
  `m+1 ≤ j`.
- None with the proved small-depth facts either: `k = 0` at depth ≤ 2 and `k = 2` at depth 3 are
  better than the route's `k = j`, which is allowed.
- The corpus example `e/x − log x` (`EMLHeightVsDepth` docstring) has KS-`eh = 0`, as the docstring
  says.
- `eh` is germ-invariant and is **bounded** edge by edge, never descended on, so mechanisms 1–5 do not
  apply.
- Mechanisms 6–8 are reductions or terminal-cell equivalences. Mechanism 7's
  `terminalCell_of_class_is_the_conjecture` says the floor for a larger class implies the conjecture.
  Here the larger class `𝓗_{≤k}` has its floor supplied by external theory, so the "enlarging buys
  nothing" *rhetoric* of §5 item 7 is refuted, but no *theorem* of the corpus is contradicted.
- The note's sentence "Each of the eight mechanisms … concerns a parameter that must strictly
  decrease" is loose for 6–8, which die on base cases rather than on descent. The conclusion
  (they do not apply) is right.

---

## 7. The sharp height

- **`TowerLowerBound`:** exact (`d(Tₙ) = n`).
- **`GrowthEnvelope`: settled, and the note misses it.** The upper bound is `j + 1` (route). For the
  lower bound, take `j ≥ 1` and `c ∈ (0,1)`. Then `⟨T_{j−1}, c⟩` has depth exactly `j` and evaluates
  to `T_j(x) + |log c| > T_j(x) ≥ T_k(x)` at every real `x`, for every `k ≤ j`. So the sharp growth
  height is **exactly `j + 1` for `j ≥ 1`**, and `0` at `j = 0` (leaves `c` and `x` are at most `x`
  eventually). The note's "the sharp height is not settled" should be restricted to decay and approach.
- **`DecayFloor`:** route `j`. Lower bound `j − 2` for `j ≥ 4`, from the problem statement's family
  `exp(1 − T_{j−3}(x) − M)` with `M > 1`. That family has depth `j` (`⟨T_{j−4}, e^{−M}⟩`, then `eTree`,
  then `⟨0,·⟩`, then `eTree`) and lies below `exp(−T_{j−3})` at every `x`. The problem statement calls
  this lower bound numerical, but the inequality is elementary, so it should be provable. So the sharp
  height is in `[j − 2, j]`. **Not settled**; the note is right.
- **`EmlGermApproach`:** route `j + 1`, measured `max(j − 2, 0)`. **Not settled**; the note is right.
- **The note's guess that "Prop. 2.8 is the likely place the slack sits" is not supported by the
  extremal family.** On `deepDecay m` every `exp` edge has `level = eh`, so Prop. 2.8 is tight there.
  - The slack is at the **log edge**: `log ∘ T_{m+2} = T_{m+1}`, so `eh` drops by one while depth rises
    by one. That accounts for `depth − eh = 2` on `deepDecay`. Lemma 2.13's bound `eh(log b) ≤ eh(b)`
    is not sharp when `lm(b)` is a pure monomial of top height.
  - One more rung is lost in the level→tower conversion: `1/deepDecay m = T_{m+2}/e` has level `m+2`
    but is `≤ T_{m+2}`, not merely `≤ T_{m+3}`.

  So a sharper argument would need a signed or log-aware height, not a sharper Prop. 2.8. This is
  evidence from one family, not a proof about where the global slack lies.

---

## 8. Lean outline (nothing below was compiled; no lake or lean was run)

### What cannot be reused as is

`HeightModel` (`EMLHeightInterface.lean`) has `eh : (Real → Real) → Nat`, with `eh_sub`, `eh_exp` and
`eh_log` quantified over **all** functions. KS's height is `ℤ ∪ {−∞}`-valued and defined only on germs
in `𝓗`, so it is not an instance as it stands. An instance needs an `ℕ`-valued extension to every
`Real → Real` that satisfies the closure clauses. The obvious extension, `eh := 0` off `𝓗`, breaks
`eh_sub`: `T₅ = (T₅ + sin) − sin`, both operands are outside `𝓗`, and `eh(T₅) = 5`. I did not settle
whether some cleverer extension exists. The architecture `decayFloor_of_heightModel` plus
`LeadingMonomialFloor` is the right *shape*. The fix is to make the height a **predicate filtration**,
which amounts to an `ENat`-valued height.

### One proposed axiom (Prop-valued, owner's approval required)

```lean
/-- A filtration of functions by germ height, closed like the EML grammar, with a uniform floor.
Intended model: `P k f :⇔` the germ of `f` at `+∞` lies in Kaiser–Speissegger's `𝓗` (germs definable
in `ℝ_an,exp`) and `eh ≤ k`. -/
structure GermHeightFiltration where
  P      : Nat → (Real → Real) → Prop
  mono   : ∀ k f, P k f → P (k + 1) f
  const  : ∀ c : Real, P 0 (fun _ => c)
  ident  : P 0 (fun x => x)
  sub    : ∀ k f g, P k f → P k g → P k (fun x => f x - g x)
  exp_le : ∀ k f, P k f → P (k + 1) (fun x => exp (f x))
  log_le : ∀ k f, P k f → P k (fun x => log (f x))          -- MachLib's totalised log
  floor  : ∀ k f (X₀ : Real), P k f → (∀ x, X₀ ≤ x → 0 < f x) →
             ∃ X₁, X₀ ≤ X₁ ∧ ∀ x, X₁ ≤ x → exp (-(EMLTree.towerFn k x)) ≤ f x

axiom ks_germHeightFiltration : Nonempty GermHeightFiltration
```

**Soundness in the intended model** (ℝ, real `exp`, totalised `log`, `P` as in the docstring):

| field | justified by |
|---|---|
| `mono` | trivial |
| `const`, `ident` | `eh ∈ {−∞, 0}` |
| `sub` | Cor. 2.16(3), Lemma D |
| `exp_le` | Lemma A: Prop. 2.8, Lemma 2.3(2) |
| `log_le` | Lemma B: Lemma 2.13 plus eventual sign |
| `floor` | Lemma D plus Lemma E: Cor. 2.5, 2.16(2),(3), Facts 4.1 / [5], o-minimality [10, 12] |

This is sound only if MachLib's existing `Real`/`exp`/`log` axioms hold in standard ℝ with totalised
`log`, which I assume is already the corpus's stance.

**Content check, in the corpus's own idiom.** `P := fun _ _ => True` satisfies every field except
`floor`. `P := fun _ _ => False` satisfies `floor` and fails `const`. So neither half is free, which
answers the §6 "closure axioms carry no content" trap. The axiom spends trust on the uniform floor
for a germ-height filtration and on the closure clauses. It does not spend trust on any obligation
verbatim, which is in the spirit of the problem statement's §9.

Stating the axiom as `Nonempty …` (a `Prop`) avoids a data axiom. Every target is a `Prop`, so
`obtain ⟨F⟩ := ks_germHeightFiltration` is enough.

### Provable from it in Lean, with no further axioms (sketches)

1. `F.mono_le : k ≤ k' → F.P k f → F.P k' f`, by induction on `k' − k`.
2. `F.le_ehTree : ∀ t, F.P t.ehTree t.eval` and `F.le_depth : ∀ t, F.P t.depth t.eval`. This is
   structural induction, the same four lines as `HeightModel.eh_le_depth`, using `const`, `ident`,
   `exp_le`, `log_le`, `mono_le` and `sub`. One check is needed: that `(eml A B).eval` unfolds to
   `fun x => exp (A.eval x) - log (B.eval x)`. The existing proof already relies on this.
3. **`DecayFloor`** with `k := j`: `F.floor j t.eval X₀ (mono_le … (F.le_depth t)) hpos`.
4. `F.ceiling : F.P k f → ∀ X₀, ∃ X₁ ≥ X₀, ∀ x ≥ X₁, f x ≤ towerFn (k+1) x`. Proof: `sub` with
   `const 0` gives `P k (0 − f)`; `exp_le` gives `P (k+1) (exp ∘ (0 − f))`, which is positive
   everywhere (`exp_pos`); `floor` gives `exp(−T_{k+1}) ≤ exp(0 − f)`; then `log_exp` or order
   reflection of `exp` gives `f ≤ T_{k+1}`. Needs an order-reflection lemma for `exp`. MachLib has
   `exp_monotone`, `exp_injective` and `log_exp`.
5. **`GrowthEnvelope`** with `k := j + 1`: `F.ceiling` applied to `F.le_depth`.
6. **`EmlGermApproach`** with `k := j + 1`: `sub (exp_le (A)) (mono (C))`, then `floor`. Alternatively
   `emlGermApproach_of_decayFloor` (`EMLGermApproach.lean:154`), at the cycle's cost in height.
7. **`TowerLowerBound`**: from `depth u < n` get `n ≥ 1` and `P (n−1) u.eval`. `Meets` and `funext`
   give `P (n−1) (towerFn n)`. `sub` with `const (−1)` gives `P (n−1) (fun x => towerFn n x − (−1))`.
   `F.ceiling` at `k = n−1` gives `towerFn n x + 1 ≤ towerFn n x` at some `x`, which is false. **No
   separate tower axiom is needed.**
8. **`TowerReducesToSign`**: `fun _ => towerLowerBound`. The ledger's
   `towerReducesToSign_iff_towerLowerBound` then agrees.

The ledger effect, for the owner to decide: all five rows would become dischargeable under one
listed trusted axiom, and both open units would close (the `TowerLowerBound`/`TowerReducesToSign`
unit and the decay/approach/growth cycle). The corpus convention probably wants the discharge marked
as resting on `ks_germHeightFiltration` rather than shown as plain green, but I have not checked how
the gate treats axiom-dependent dischargers.

### Alternatives, more or less trust

- **More granular:** split the structure into an opaque `P` plus one axiom per field. That is the
  same content, with more lines in the trusted list.
- **Less granular, and worse:** axiomatise `DecayFloor` and `TowerLowerBound` directly as cited
  corollaries. That is the smallest Lean change, but it spends trust on the obligations themselves,
  which the problem statement's §9 rejects.
- **Nothing in [KS] §2 is provable inside MachLib** without building convergent power series,
  definability and o-minimality. Every cited fact enters through the one structure axiom, and every
  EML-specific step (the induction, the floor and ceiling transfer, the tower contradiction) is
  provable.

---

## 9. Corrections the note itself needs

1. **Sources:** [KS] Prop. 2.14 cites **[10, Cor. 4.7]** = van den Dries–Macintyre–Marker, *The
   elementary theory of restricted analytic fields with exponentiation*, Ann. Math. 140 (1994)
   183–205. It is not the LE-series paper (APAL 111, 2001, which is [11]). For EML germs the
   dependence can be dropped (§3, remark).
2. **Prop. 2.14 paraphrase:** the paper gives *some* `k, l, ν` with `level(f) = k − l`, not the
   inequality for any `k, l` with that difference. The derivation of "level ≤ j ⇒ below `T_{j+1}`"
   needs the short calculation in Lemma E. Facts 4.1(2) gives it in one line.
3. **Tower step:** `level(Tₙ) = n` is uncited. It is Facts 4.1(1),(3) (p. 26, [5]) or Remark 2.2(1).
   Better: use the `Tₙ + 1` argument, which needs neither.
4. **Values of `eh`:** say they lie in `ℤ ∪ {−∞}` on `𝓗`, and that the subtraction step uses
   Cor. 2.16(3) at a natural-number bound.
5. **Prop. 2.8 for `a → −∞`:** `level` is undefined there in [KS]. Use `−a` and the reciprocal, or the
   first paragraph of the proof.
6. **"Sharp height not settled":** restrict it to decay and approach. Growth is exactly `j + 1`
   (`j ≥ 1`) and the tower bound is exact.
7. **Slack location:** drop or qualify "Prop. 2.8 is the likely place"; on the extremal family the
   slack is the log edge plus the level→tower rung.
8. **Citation form:** the published title is plural ("Analytic continuation**s**…"), Trans. AMS 371
   (2019) 5203–5246. Check theorem numbers against the published version before an axiom docstring
   cites them.

---

## 10. Confidence

- **The assembly (§§3–6) given [KS] §2: high, about 90%.** Every step is either a stated result of §2
  or a few lines on top of one, and I found two independent derivations of the only step not stated
  in one place. The remaining 10% is that I am one reader, checking analysis that rests on
  "left to the reader" claims in [KS] (§5 item 4). A specialist's confirmation would remove most of it.
- **The heights `j`, `j+1`, `j+1` and the tower bound:** same confidence.
- **Growth sharpness at `j + 1`:** very high. The witness is elementary.
- **Whether `HeightModel` can be instantiated:** unresolved. I only showed that the obvious extension
  fails.
- **Nothing was compiled.** The Lean outline is a design sketch, not checked code.
