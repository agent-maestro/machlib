# CLAUDE.md — MachLib

**What this is.** A Mathlib-free Lean 4 corpus that proves things about EML kernels — the little
functional language Forge compiles to hardware — so that claims about compiled silicon rest on
machine-checked theorems rather than on prose.

## Architecture

Everything of substance is under **`foundations/`** (the repo root is docs, evidence, and site
material). `foundations/MachLib/` holds **1 107 `.lean` files** (818 top-level + 289 in subdirectories) /
**266 111 lines**, re-exported through the aggregator
**`foundations/MachLib.lean`** — a module not reachable from there is **invisible to
`lake build` and to every gate**, which is the single most common way to ship dead work.

**Proof counts come from the theorem ledger and from nothing else** (the owner's ruling, 2026-10-10: "a
text search is not an acceptable basis for reporting the number of proved mathematical results"). Run from
`foundations/`:

```bash
python3 tools/theorem_ledger/ledger.py                            # the counts, ~11 s warm, peak ~1.5 GB
python3 tools/theorem_ledger/ledger.py --out theorem_ledger.json   # plus every theorem's record
python3 tools/theorem_ledger/ledger.py --check theorem_ledger.json # is that ledger still this tree's?
```

It reads the environment `AxiomLedger.lean` checks (`import MachLib`, `import MachLib.FPGrounding`), takes
every theorem's `#print axioms` footprint (`Lean.collectAxioms`) and classifies it against that file's LIVE
`trustedFootprint` and `knownAxioms`. Measured 2026-12-08, after the same checker's soundness over Lean core's `Rat` joined the aggregator (`CertCheck.CorpusQ`, Forge RULINGS LC8: 45 theorems, every one approved-policy), and 2026-12-07, after LC7's module-free checker joined the aggregator (`CertCheck.Corpus`: 21 theorems, every one approved-policy; the 86 generated instances stay outside it), and 2026-12-04 (late), after L1's library modules joined the aggregator (`Recip`, `RecipN`, `RecipNSound`, `ExpUnitN`, `ExpWalk`, `ExpWalkSound`: 26 theorems, every one approved-policy; the generated runs stay outside it), and earlier that day after Forge's certificate checker (see "Forge's certificate checker: `CertCheck`" below; 201 theorems, every one approved-policy), and before that 2026-10-30, after the fixed-point network lemmas; `conditional` last moved on 2026-10-27, with the implicit-function repair and the owner's admission of
the bivariate-derivative and `floor` axioms (see "The implicit-function axiom was false" below):

| count | value | meaning |
|---|---|---|
| declarations | **13 144** | non-auxiliary declarations, every kind, in MachLib's own modules |
| theorems | **9 854** | = approved-policy + conditional + unchecked |
| kernel-checked | **9 853** | no `sorryAx`, no compiler trust, only declared axioms |
| axiom-audited | **9 853** | footprint computed and classified (= kernel-checked by construction) |
| approved-policy | **9 746** | every axiom in the footprint is in `trustedFootprint` |
| conditional | **107** | on declared axioms outside it, named per theorem (mostly `eml_tree_analytic_on_interval`, `HasDerivAt_sqrt`, the decimal `log`/`exp` bounds, `pi_upper_bound`) |
| unchecked | **1** | `halve_in_unit_sorry`, the allowlisted `sorryAx` |

The **265** tracked `.lean` files under `MachLib/` that the environment does not contain (`Discovered/`'s 253 and
12 documented-unreachable top-level files) are reported as FILES ONLY: nothing elaborated them in this
environment, so none of their theorems is counted, by the ledger or by anything else. The line count is
`git ls-files 'MachLib/*.lean' | xargs cat | wc -l`, from the same directory. **Every file count here is over
git-TRACKED files** (since 2026-09-14): `MachLib/Discovered/.gitignore` ignores whatever the auto-prover emits
until someone adds it by hand, and 39 such local-only files had this machine print 1 116 files while CI printed
1 077. The scripts read `git ls-files`; the gates still examine every file on disk.

**Every theorem count this file carried before 2026-10-10 was a text count, and three were wrong**: `5 851` by an
unrecorded method, then `8 231` (almost certainly the **unquoted-glob inflation** below), then `8 117` from
`tools/count_theorems.py`, which the ledger shows was 1 308 SHORT, net: 27 of its lines sit in files the
environment does not contain, and it cannot see a theorem whose line begins with a modifier or attribute --
`private theorem` alone is 1 090 of the ledger's theorems. That script is a lint now, kept for its self-test, and
says so in its output. Do not restate a count without re-running the ledger.

**`MachLib/Discovered/` (253 tracked files) is deliberately outside the aggregator**: each file is
self-contained and they cannot be imported together; it is the Forge `@verify(lean)` corpus and has
its own harness, `scripts/closerate.sh`. The numeric
substrate is **`MachLib.Real`**, an *axiomatised* real field (its axioms are counted and disclosed by the ledger below and in
**`foundations/AXIOM_MANIFEST.md`**): there is no Mathlib, no `Complex`, and
`Real.log` is **totalised** — `log y = 0` for `y ≤ 0`, which is load-bearing in EML proofs and a
frequent source of surprise. Custom tactics **`mach_ring`** and **`mach_mpoly`** replace `ring`/
`linarith`.

## The axiom count, reconciled (do not re-derive this)

`lake env lean AxiomLedger.lean` reports **202 axioms pinned**. That number decomposes exactly, and
grepping the sources will *not* reproduce it:

```
176  MachLib.*   axioms in the environment after `import MachLib`
 32  Certcom.*   IEEE-754 floor axioms
---
208  = what the ledger pins
```

(Re-derive the split with a `#eval` over `getEnv` partitioning `.axiomInfo` by name prefix — that is
how these two were measured, not by grep; last on 2026-10-27, after two false Forge-bridge axioms were removed, and before that the same day after `HasDerivAt2_sub` and `hasDerivAt_implicit` were proved; on 2026-10-26, after five derivable axioms were proved; before that on 2026-10-05, after the muses' review of E made theorems of
seven more -- see "The muses' review of E" below.)

A further **15** axioms are present but *not* pinned — they are Lean's own kernel/compiler trust
base, not project axioms: `propext`, `Classical.choice`, `Quot.sound`, `sorryAx`, `Quot.lcInv`,
`Lean.{ofReduceBool,ofReduceNat,trustCompiler}`, `isScalarObj`, and the `lc*` compiler internals.

**Why grep disagrees:** `grep -c '^ *axiom '` over `MachLib/*.lean` returns **292** (525 including
subdirectories, which the environment mostly does not see). When this was last decomposed by hand the
gap was docstring prose plus axioms in unreachable modules; those two sub-counts are **not**
re-derived here and should not be quoted as current. Use the environment (`getEnv`, `.axiomInfo`), never grep —
this is the same rule as *"axiom-absence claims must be read off `#print axioms`."*

## How many of them are MODELED (the number a reviewer actually wants)

The count above says how many axioms there are. It says nothing about whether they are
*satisfiable* — and a disclosed-but-misstated axiom is worse than an undisclosed one, because the
disclosure buys confidence the statement has not earned. The honest headline is **"zero unmodeled
axioms"**, never "zero axioms".

The check cannot live here: MachLib is Mathlib-free, so nothing inside it can exhibit a model.
It lives in the sibling project **`monogate-lean`**, which imports *both* Mathlib and MachLib and,
for each trusted axiom, verifies a Mathlib term inhabits the axiom's **interpreted type**
(`MachLib.Real ↦ ℝ`, `exp ↦ Real.exp`, …). That is a certificate *about* MachLib, never a
dependency *of* it — the Mathlib-free property is untouched.

Current state — read `foundations/AXIOM_MANIFEST.md`, which is **generated**, one row per axiom:

| class | n | |
|---|---|---|
| witnessed | 105 | a Mathlib term inhabits the interpreted type, kernel-checked |
| mapped | 14 | carrier/function symbols — interpreted, not propositions |
| standard | 3 | `propext`, `Classical.choice`, `Quot.sound` |
| **float-bridge** | **32** | about IEEE floats — **no Mathlib witness can ever discharge these** |
| tracked gap | **0** | closed 2026-09-02; every witnessable axiom is witnessed |
| unmodeled | **0** | gate 13 fails if this is ever nonzero |

**Every mathematical axiom in the trusted footprint now has a kernel-checked Mathlib witness.**
`107 + 14 + 3 + 32 = 156` (2026-10-27, when the bivariate-derivative and `floor` axioms joined; it read `96 + 12 + 3 + 32
= 143` from 2026-10-05, and `119` and `166` before that, two rounds stale -- gate 13 counts these, and since 2026-10-27
`prose_counts.json` checks this table's two middle rows). The only axioms without one are the 32 float-bridge rows, which are
unwitnessable *in principle* rather than pending — see below.

**The 32 float-bridge axioms are a different kind of trust and must not be averaged in.** Most
assert a concrete float `exp`/`atan`/`sqrt` rounds to within `ε` of the real function, six (`real_fpfinite`,
`real_round_finite`, `real_exp_finite`, `real_sinh_finite`, `real_cosh_finite`, `real_log_finite`, all 2026-09-14) that a
float result is finite, three (`float_lit_1_5`, `float_lit_0_4`, `float_lit_0_05`) what a PID gain's `Float` literal is, and one
(`real_abs_eps_eq_zero`) that the runtime `abs` is exact. Mathlib has
no IEEE-754 semantics, so they are validated by *measurement*, not by a model. **This is what a
hardware certificate actually rests on** — anyone shown an atan/tan bench certificate should be
pointed at that block first.

**They are measured now, and nine were false as stated.** `tools/float_bridge/measure.py` (in
`check_all.sh`; local only, because its pins are this machine's glibc) measures every float-bridge axiom
it can express against a 256-bit reference, checks the runtime's floats bit for bit against Lean's own
`#eval`, carries too-tight controls that must fail, and fails the run when a pinned number in
`tools/float_bridge/registry.json` moves, a statement changes, or a row fails. On 2026-09-14 it found
`real_tanh_rounds` false (restated: finite inputs, `2u`), and then, with inputs widened adversarially,
`real_fpbridge`, `real_round_bounds`, `real_exp_rounds`, `real_sinh_rounds`, `real_cosh_rounds`,
`real_log10_rounds` and `real_tan_rounds`, and, once inputs whose result lies just above a power of two were added for
`log`, `real_log_rounds` (at `u` it fails at 20 inputs, max `1.0162u`; its pin had read exactly `1.000000` of the bound,
which was a warning, not a pass). **All are restated from the measurement and none is
acknowledged violated now**: `real_fpbridge` is `FPBridgeFinite` (finite results, and a product's exact
value `0` or at least `DBL_MIN`), `real_round_bounds` excludes nonzero reals below `DBL_MIN` and above
`DBL_MAX`, and the primitives need finite inputs or results (`exp` also an exact result of at least
`DBL_MIN`) with constants glibc actually meets: `exp` and `log` 2u, `sinh` and `cosh` 4u, `log10` 3u, `tan` 2u. Each old
statement is kept in the registry as a control that must still fail. The price is in the grounded theorems'
statements, and it is deliberately visible there: they take `hsafe : FloatSafe …` (the float side
conditions at each node of the kernel's evaluation) and, where a primitive needs one, a result-finiteness or
`DBL_MIN` hypothesis. Lean itself proves none of those for a concrete input. Read each axiom's docstring,
and the registry, before citing a grounded bound.
**No float-bridge axiom admits a non-finite input** (2026-09-14). Eight older rows (`log`, `sqrt`, `asin`, `acos`, and the
`sin`/`cos`/`atan`/`abs` eps forms) quantified over `±∞` and NaN, where `realToR` has no value. None was false there alone,
but on glibc's values at `+∞` they forced `realToR (+∞) ≤ −1`, `real_abs_eps ≥ 2` and `real_atan_eps ≳ 3π/4`, and beside
`real_abs_eps = 0` they had NO reading: `abs_exact_inconsistent_with_unrestricted_forms` (`MachLib/FloatBridgeNonFinite.lean`)
derives `False` from their old statements and three runtime equations Lean cannot prove. All now take `a.isFinite = true`
(narrowing only), and the harness refuses to read a statement that admits a non-finite input. **Narrow a bound over
`Float` to finite inputs before pinning any constant in it.**
**Since 2026-09-15 the runtime `sinh` and `tanh` call `expm1`** (forge's `libmonogate.h`), which stopped their
cancellation below `1`; `Prims` gained its fourteenth field. Lean core has no `Float.expm1`, so `leanPrims` binds
`Certcom.floatExpm1`, an `@[extern "expm1"]` in `foundations/CertcomLibm.lean`, a `lean_lib` of its own with
`precompileModules := true`: Lake compiles it with the toolchain's bundled `clang` and loads the library under `lake build`
and `lake lean`, so `native_decide` and the harness's Lean cross-check evaluate it (the cross-check compares it with C
`expm1` bit for bit). `real_sinh_rounds`, `real_sinh_finite` and `real_tanh_rounds` were re-measured on the new bodies
with their statements unchanged. `tanh` splits its two `expm1` forms at `0.5`, not at glibc's `1`, because glibc's split
rounds further from `tanh` in absolute error, the unit `real_tanh_rounds` bounds (forge's
`tools/scripts/measure_runtime_hyperbolics.py` prints both).
**Checked on 2026-09-14, then changed three times the same day by approved axioms.** Nothing in the environment concluded that
a float is finite, so only a constant leaf of `eml_tree_grounded` was instantiated. The owner approved the range axioms
`real_fpfinite` and `real_round_finite` with `u_lt_one` (`MachLib/FloatSafeInstances.lean`: the determinant and `x + y`),
then the literal axioms `float_lit_1_5`, `float_lit_0_4`, `float_lit_0_05` (narrow on purpose: Lean's `Float.ofScientific`
is not correctly rounded in general, and the generic statement is a harness control that fails), the libm finiteness
axioms `real_exp_finite`, `real_sinh_finite`, `real_cosh_finite`, `real_log_finite`, and `u_le_half` (`u + u ≤ 1`), and last
`u_le_inv_two_pow_52` (`u ≤ 2⁻⁵²`) and `real_abs_eps_eq_zero`, each measured or witnessed before it was added
(`u_lt_one` and `u_le_half` are theorems from `u_le_inv_two_pow_52` since 2026-11-24). `MachLib/GroundedPIDInstances.lean` instantiates `pid_grounded` and fourteen of
the fifteen primitive forms, and a determinant specimen through the `DBL_MIN` branch; `MachLib/GroundedEMLInstances.lean`
instantiates `eml_tree_grounded` at three `eml` trees and two of the three `eml_var_var` forms; `GroundedLogCoshInstance.lean`
instantiates `pid_log_cosh_grounded` (on `u ≤ 2⁻⁵²`) and `GroundedBudgetInstances.lean` the four `LibmBudget` forms (on
`real_abs_eps = 0`; the `sin`/`cos`/`atan` budget is the symbolic sum of their eps constants). Every instance has a specimen.
**Not instantiated, and not instantiable for binary64:** `eml_var_var_certcom_witness_grounded`. Its `hMB` forces
`B > ext 15 ≈ 48.7` (`emlVarVar_combinedBoundE_eq`: the encoder's bound is `14`), so its error is at least `u·exp B`, about
`1.5·10⁵` at `u = 2⁻⁵³`; no upper bound on `u` helps. Two traps those
modules avoid: no trusted axiom bounds `exp` from above (they derive `exp n ≤ 4ⁿ` from `1 + x ≤ exp x`), and
`mach_decimal`'s order arms rest on `realOfScientific_le_of_nat`/`_lt_of_nat`, which were untrusted axioms when these
modules were written (theorems on trusted axioms since 2026-10-04), so they use `grounded_decimal`. Their docstrings say more.

> **It went dark once, for 33 days, and nothing said so.** MachLib moved to Lean v4.32.2 on
> 2026-07-31; `monogate-lean` stayed on v4.14.0. Because it requires MachLib *by path*, it was
> compiling MachLib's current source under the old toolchain and could not build — while the
> ledger went on reporting "trusted", because "trusted" meant *listed* and the thing that turns
> listing into evidence was not running. Its `trustedFootprint` was also a hand-pinned snapshot
> (78 names against a live 149) whose own cross-check passed **against the copy**; it had drifted again to 152 against
> 167 by 2026-09-14, and since then it is READ from the live ledger on every build, with a control. When it was
> finally rebuilt it rejected two witnesses immediately — Mathlib v4.32 had *flipped*
> `add_lt_add_left` to add on the right. **Gate 13 (`tools/soundness_witness_audit.py`) now fails
> on toolchain skew between the two repos**, on any trusted axiom with no witness and no
> classification, and on a stale excuse entry. Never re-pin that footprint by hand.

## The owner's axiom audit (2026-10-04)

Forge's proofs rested on twelve MachLib axioms its policy did not admit. The owner's rule: a law the other
axioms prove is PROVED here, not registered there; a law the model is defined by is registered with its
statement. The outcome:

- **Proved, axiom gone (9):** `exp_zero` (from `exp_add`, `exp_pos`), `lit_one_eq` (it IS
  `realOfScientific_one_dot_zero` through `instOfScientific`), `one_div_nonneg_of_pos` (trichotomy),
  `tanh_lt_one` and `neg_one_lt_tanh` (`Linarith.lean`, from `tanh_eq_sinh_div_cosh` and the sinh/cosh
  defining equations; `cosh` positivity recomputed from `cosh_eq`, so not `cosh_pos`), and the four `exp10`
  axioms (`exp10` is a definition in `Log.lean` now, so `exp10_def` is `rfl` and `exp10_zero`,
  `exp10_log10_inverse` follow). Pinned 256 -> 247; trusted 169 -> 166 (the five that were trusted left;
  `realPow` and `realPow_nonneg` joined, witnessed by `Real.rpow` in monogate-lean).
- **Primitive, registered by Forge with their statements:** `div_zero` (divR is opaque; nothing else fixes
  `a / 0`), `realPow`, `realPow_nonneg` (the opaque power), `exp_lt` (independent of exp's other laws:
  `b^x`, `0 < b < 1`), `exp_surj` (the existence law `log` is defined from). The ledger's
  `primitiveByConstruction` and `derivableInPrinciplePinned` now name them with reasons.
- **Found derivable, NOT converted** (the audit's scope was the twelve): `one_div_pos_of_pos`,
  `zero_ne_one_ax`, `HasDerivAt_sub` (gated derivations already exist), `mul_lt_mul_of_pos_right`, the three
  `realOfScientific_*_dot_zero`, `exp_pos` (from `exp_add` and `exp_surj`), `lit_zero_eq`,
  `div_lt_one_of_pos_lt`, `cosh_pos`. Forge admitted the registered ones as `DERIVABLE_LEMMA`. ALL converted
  the same day except `zero_ne_one_ax` -- see the next section.
- The three file-local helper constants Forge's artifacts declare (`d1`, `bs_d2`, `pid_anti_windup`) are not
  MachLib's and are not admitted.

## The muses' E round (2026-10-04): provable means proved -- within the sub-theory an axiom serves

The owner forwarded two rulings on Forge's Evidence Values review that reached MachLib: "convert all of the
remaining provable ones, and make 'provable => proved' policy: the 'could prove but still states' count goes
to zero and stays there", and "the three `realOfScientific_*_dot_zero` entries are urgent rather than optional:
an axiom asserting how a literal denotes is the Lean-real-number form of the Float.ofScientific trap, and it is
exactly where a wrong number hides by fiat." The outcome, 23 axioms; pinned 247 -> 224 (`MachLib.*` 215 -> 192,
`Certcom.*` 32), trusted 166 -> 149:

- **Two DEFINITIONS where there were axiomatised functions.** `natCast` is a recursion (`0`, `+ 1`), so
  `natCast_zero`/`natCast_succ` are `rfl`. `realOfScientific m s e` -- the function every decimal literal
  elaborates to -- is `natCast m / natCast (10^e)` (or `*` when `s` is false), so the seven axioms that said
  what it returns (`_pos`, `_one/_two/_three_dot_zero`, `_le_of_nat`, `_lt_of_nat`, and `_clears` from
  `Decimal.lean`) are theorems in `Basic.lean`. Both are `attribute [irreducible]` AFTER their equations are
  proved: Lean cannot derive an equation lemma for a definition already irreducible ("failed to generate
  equational theorem", met), and a defeq check must never unfold `natCast 1000000` into a million additions.
- **Every other derivable axiom PROVED at its own declaration site**: `archimedean` (`Basic.lean`, from
  `sup_exists`), `one_div_pos_of_pos`, `mul_lt_mul_of_pos_right`, `div_lt_one_of_pos_lt` and `lit_zero_eq`
  (`Basic.lean`, from `Linarith.lean`/`Forge.lean`, whose own docstrings said "the derivation goes into a
  future Basic.lean cleanup"), `exp_pos` (`Exp.lean`: `exp x` is `exp (x/2)` squared, and not `0`, or
  `exp z = exp x * exp (z - x) = 0` for every z, which `exp_surj` forbids -- WITHOUT `exp_zero`, which is proved
  from it), `cosh_pos` (`Hyperbolic.lean`), `HasDerivAt_neg`/`HasDerivAt_sub` (`Differentiation.lean`), and
  `pi_pos`, `pi_gt_one`, `pi_gt_three` (`Trig.lean`, from `pi_lower_bound`: three axioms in three files for
  consequences of one). `pi_lower_bound` joined `trustedFootprint` for it, witnessed in monogate-lean by
  Mathlib's `Real.pi_gt_d6` -- 53 headline and spine theorems that rested on `pi_pos`/`pi_gt_one` rest on it.
- **`zero_ne_one_ax` STAYS AN AXIOM, and AxiomLedger is what said so.** It is derivable from the ORDER axioms
  (`AxiomMinimality.zero_ne_one_derivable`), not from the FIELD axioms -- the zero ring satisfies those -- and
  `algebraFootprint` holds 326 algebra-spine theorems to the field axioms alone. Converted, it put `ltR`,
  `lt_irrefl_ax` and `zero_lt_one_ax` into 33 of them and the ledger FAILED. "Provable" is judged within the
  sub-theory an axiom serves; `0 ≠ 1` is primitive for the field. Run AxiomLedger.lean before converting
  anything: a derivation that crosses a footprint it holds is not a conversion.
- `derivableAxioms` is EMPTY and `tools/axiom_ledger/check_derivable.py` FAILS on any entry: a derivation found
  later is a reason to convert, never to record. Its specimen's genuine circular witness moved from
  (`archimedean`, `npow_half_tendsto_zero`) -- `archimedean` is a theorem now -- to (`sup_exists`,
  `archimedean`), its control asserts the ledger declares none instead of passing over an empty list, and a
  fourth case shows a clean derivation still fails the policy.
- TRAP, CLOSED 2026-10-05: `trustedFootprint` could name something that is no longer an axiom and AxiomLedger
  stayed OK. Two did (`archimedean`, `realOfScientific`); gate 13 (monogate-lean's bridge) found them UNACCOUNTED,
  and its double-count canary failed beside them, because a sum already broken cannot be broken by a canary.
  AxiomLedger's check (8) holds every trust list to the environment now -- see the next section.
- monogate-lean retired 18 witnesses (121 -> 104 with `pi_lower_bound` added; its commit message says 19, counted
  before `zero_ne_one`'s was restored), witnesses `pi_lower_bound`, and CHECKS that its interpretations of the two
  new definitions agree with them (`interp_agrees_natCast`, `interp_agrees_realOfScientific`) instead of
  interpreting them by fiat: 104/104 witnessed, 149 trusted = 102 witnessed + 3 standard + 12 mapped + 32
  float-bridge + 0 gap. Forge's registry is policy `2026-10-04.2`: 70 -> 58 rows, 0 derivable, `zero_ne_one_ax`
  re-registered PRIMITIVE, and `HasDerivAt_of_eq` admitted: `HasDerivAt_sub` is proved through it now, and the
  chain-2 Khovanskii headline's trail rests on it.
- NOT done that day, and named: `cosh_ge_one` and the base trig facts (`sin_zero`, `cos_zero`) -- DONE 2026-10-05,
  see the next section -- `sinh`/`cosh`/`tanh` as definitions (their `_eq` axioms ARE definitions stated as
  axioms), a full derivability audit of the rest, and the muse's larger restructure -- "the primitive class should
  be the named axiomatization in one file ... with a count that only decreases".

## The muses' review of E (2026-10-05): primitive in Field, derivable in OrderedField

Two memos reviewing the E round reached MachLib. Both agreed on what is below; the owner's answers set the
order of the work after it (Forge's G -> second verifier -> H -> ...).

- **An axiom belongs to the smallest theory in which it is primitive.** `zero_ne_one_ax` is recorded that way in
  `AxiomLedger.subTheoryPrimitives` -- primitive in Field (`algebraFootprint`), derivable in OrderedField
  (`orderedFieldFootprint` = the field axioms + the nine order axioms, NOT `sup_exists`), by
  `MachLib.Real.zero_ne_one_derivable` -- "rather than as 'the gate failed when we tried'" (muse 1). Check (9)
  holds an entry to what the kernel can see: the axiom is live and in the smaller allow-list, the derivation states
  the SAME type (`Expr` equality), does not cite the axiom, lies inside the larger allow-list and NOT inside the
  smaller one. "No derivation inside the smaller theory exists" is model theory (the zero ring), stated, not checked.
- **Every name a trust list carries must be a LIVE AXIOM** (check (8); muse 2: "the ledger that owns that
  population should itself require each active trusted-axiom entry to resolve to an actual current axiom"). Over
  `trustedFootprint`, `algebraFootprint`, `orderedFieldFootprint`, both disclosure lists, `primitiveByConstruction`,
  `derivableInPrinciplePinned` and `legacyDischargedAxioms`: 251 entries. ITS FIRST RUN FOUND THREE: the
  `_elambda_1` closures in `disclosedUnwitnessed`, disclosed 2026-07-16 as elaborator-synthesized axioms "of unknown
  cause". The cause was the compiler-artifact finding of 2026-07-29 (`isCompilerArtifact`'s note), and v4.23's
  compiler stopped emitting them, so for two months they disclosed nothing while check (3) -- which only asks whether
  a disclosed name sits in a footprint -- passed over them. Removed: 8 disclosed inert -> 5.
- `tools/axiom_ledger/ledger_canaries.py` plants six defects in a copy of AxiomLedger.lean (a theorem and a vanished
  name in a trust list; a derivation that states something else, lies inside the smaller theory, leaves the larger
  one; an axiom outside its allow-list) and requires each one's OWN message, beside a control that the unmutated
  copy says OK. ~45 s; in check_all.sh and CI.
- **Seven axioms are THEOREMS.** The muses named three (`cosh_ge_one`, `sin_zero`, `cos_zero`); converting them found
  four more the same addition laws prove: `sin_neg`, `cos_neg`, `sin_periodic`, `cos_periodic`.
  - `Trig.lean`: `cos_zero` from `pythagorean` and the addition laws at `0 + 0` (`s s = 2 c (s s)` and
    `c (c c) = c (c + s s)`, so `c = c (s s + c c) = s s + c c = 1`); `sin_zero` from it (`s = s + s`); `cos_neg`/
    `sin_neg` by solving the addition laws at `x + -x` as two linear equations of determinant `-1`; the periodicity
    laws from the addition laws, `sin_pi` and `cos_pi`. NO ORDER AXIOM in any of the six footprints: field algebra.
  - `Hyperbolic.lean`: `cosh_ge_one` from `cosh_eq`, `exp_add`, `exp_surj` and the order: `2 + b (a - 1)² = a + b`
    with `a = exp x`, `b = exp (-x)`, `b a = 1`. Its old docstring said this "needs square-monotonicity
    infrastructure `MachLib.Basic` doesn't expose"; it needs `0 ≤ t * t`, about twenty lines from `Basic`'s laws.
  - Both files sit BELOW `Ring` in the import graph (`Ring` imports `Forge`, which imports both), so there is no
    `mach_ring`: the proofs are `rw` chains over `Basic`'s laws with `ac_rfl` doing the rearranging (`Basic` declares
    `Std.Associative`/`Std.Commutative` for `+` and `*`). Helpers are `private` with a `_trig`/`_hyp` suffix, so no
    visible name changes (Forge's `lean_visible_names.py` regenerates byte-identical, 2734 names). TRAP, foreseen
    while writing rather than met: `rw` instantiates its lemma at the FIRST pre-order match, so `rw [add_comm] at h`
    on `1 + 1 < 1 + 1 + E` commutes `1 + 1` into itself and changes nothing -- name the arguments, or state the
    lemma in the shape the next step wants.
- Counts, read off the environment: pinned 224 -> 217 (`MachLib.*` 192 -> 185, `Certcom.*` 32); trusted 149 -> 143;
  112 headlines, 162 Option D spine theorems, 326 algebra-spine theorems, 0 leaking. monogate-lean retired six
  witnesses (`cos_periodic` was never trusted): 98/98 witnessed, 143 = 96 witnessed + 3 standard + 12 mapped + 32
  float-bridge + 0 gap. None of the seven is in Forge's registry, so its policy does not move.
- NOT done, and named: `sinh`/`cosh`/`tanh` as definitions; an HONEST derivability instrument for the remaining 185
  (muse 1: bounded automation per axiom, so "provable means proved" stops meaning "declared provable means proved");
  Flocq/Coq witnesses for the 32 float-bridge axioms (muse 1).

## The tangent line `1 + x ≤ exp x`: an axiom AND a derived twin (2026-10-11)

- **`one_add_le_exp` STAYS AN AXIOM** (the owner's ruling, option (b)). Converting it (branch
  `one-add-le-exp-theorem`, `de5ca5e3`, not merged) is correct and moved 503 footprints onto `rolle_ct` +
  `HasDerivAt_exp`, failing 29 claims whose prose says "nothing analytic -- no HasDerivAt" / "no rolle_ct" (the
  F-transcendence results, the decay ladder, the value-gap family). It is primitive in the elementary-`exp`
  sub-theory (`b^x` meets `exp_add`/`exp_lt`/`exp_surj` for every `b > 1`) and derivable once the calculus seeds
  are admitted. The full replacement is a separately reviewed change.
- **`one_add_le_exp_of_mvt`** (`MachLib/ExpTangentLine.lean`) states the same type (`Expr`-equal) from
  `mean_value_theorem_ct` + `HasDerivAt_exp`, 42 trusted axioms. It is used ONLY on `gexpr_sound`'s path:
  `exp_grow_mvt` (`ErrorAlgebraTrans`, through the tangent-parameterised `exp_grow_of_tangent`, which `exp_grow`
  also wraps) and `log_le_sub_one_mvt` (`ln_step`), so `aerr_exp`, `aerr_exp_upper`, `aerr_pow`, `aerr_ln` and
  `gexpr_sound` do not rest on the axiom, which Forge's policy does not register. 32 footprints moved, none a
  registered claim's; `exp_grow` and `log_le_sub_one` keep theirs.
- **Do not cite the `_mvt` names from the elementary routes**, and do not move `exp_grow`/`log_le_sub_one` onto
  the derived theorem: either puts calculus into a footprint a claim forbids it in. Run the claim audit first.

## Five derivable axioms proved (2026-10-26)

`exp_tangent_line_strict`, `exp_gt_two_x`, `tanh_zero`, `sqrt_one` and `u_le_one` were axioms that trusted axioms
prove, the class the owner's "provable means proved" policy (2026-10-04) says must not exist. The 2026-10-04 audit
covered a named list, so these five were never examined. Each was the only untrusted axiom in many conditional theorems'
footprints: proving them moved **134 theorems from conditional to approved-policy** (461 -> 327, read off the theorem
ledger before and after). `u_le_one` is the conditional half of the owner's ruling U1
(`docs/machsig/OWNER_RULINGS_2026-10-14.md`); its other half, `u_lt_one` and `u_le_half` derivable from
`u_le_inv_two_pow_52`, was done on 2026-11-24.

- **How they were found.** Rank the axioms outside every approved footprint by how many conditional theorems they are
  the SOLE blocker of (`tools/theorem_ledger/ledger.py --out`, then a set difference). A sole blocker that a trusted
  axiom proves is free trust.
- **Two had to move.** `tanh_zero` is in `Hyperbolic.lean` now: `Trig.lean` sits upstream of `sinh_eq` and
  `tanh_eq_sinh_div_cosh`, and every consumer already imports `Hyperbolic` (through `Forge`). `sqrt_one` moved below
  `le_sqrt_of_sq_le`/`sqrt_le_of_le_sq` in the same file. Neither file has a ring tactic; the proofs are spelt out from
  `Basic`'s laws the way `cosh_pos` is.
- **`exp_gt_two_x` needs no division**: tangent line at `0` for `x < 1`, at `1` (`exp x = e·exp (x−1) ≥ e·x`, `e > 2`)
  for `x > 0`.
- **Gate 14 cannot pass this without a reviewed rebaseline, by design.** A dependent theorem's footprint SWAPS (the
  untrusted axiom leaves, the trusted ones its proof uses enter), and the gate fails on any entering axiom. The route
  that worked: commit the Lean change, `trust_gate.py --update` (an UNREVIEWED baseline, which the gate refuses),
  generate a transition report (`docs/machsig/transition_2026-10-26.py` is the template: the machine block from the
  gate's own `gate_transition`, plus checks C1-C7 that can each fail), an independent review, the owner's sign-off,
  THEN the stamp, and a `--no-ff` merge. Never stamp a baseline nobody reviewed.
- **The gate cannot see a conversion that restates.** It sees an axiom "gone" and a theorem "new", under different
  serializers, so `theorem foo : P'` replacing `axiom foo : P` passes it. C7 closes that for this change: the five
  theorems' types, serialized by a copy of the gate's `serExpr` (`docs/machsig/evidence-2026-10-26/statement_probe.lean`),
  equal master's axiom pins, and the copy reproduces four unchanged axioms' pins.
- **Derivable and NOT yet converted** (found by the 2026-10-26 review): `exp_exp_minus_exp_strictly_increasing` and
  probably `exp_one_lt_three`. BOTH CONVERTED 2026-11-24 -- see "Six derivable axioms proved (2026-11-24)".
- **Still conditional, and not derivable from the trusted axioms as far as checked:** the `HasDerivAt2*` family and
  `hasDerivAt_implicit` (about 140 theorems together), `floor` (63; 61 of them moved when it was trusted),
  `eml_tree_analytic_on_interval` (22). The first two were witnessed and admitted on 2026-10-27, after the implicit axiom
  turned out to be false, and two of them proved derivable after all (next section).

## Six derivable axioms proved (2026-11-24)

`sqrt_zero`, `sqrt_neg_zero`, `exp_exp_minus_exp_strictly_increasing`, `exp_one_lt_three`, `u_lt_one`, `u_le_half` are
theorems of the same names and types (checked by the statement probe, C7 of `docs/machsig/transition_2026-11-24.py`).
The owner chose the round on 2026-11-24. Axioms pinned 208 -> 202; trusted 156 -> 154 (`u_lt_one`, `u_le_half` were
trusted); conditional 126 -> 107.

- **The sqrt pair** is one private lemma: `sqrt_le_of_le_sq` at `z = 0` (`y ≤ 0 · 0`) and `sqrt_nonneg` pin `sqrt y = 0`
  for every `y ≤ 0`. The negative-input convention is now fixed by the order characterisations, not assumed beside them.
- **`exp_one_lt_three` was never tried before.** The tangent line at `0`, read at `−1/6`, gives `exp(−1/6) ≥ 5/6`, so
  `15625·e ≤ 46656 < 46875 = 3·15625`: `e ≤ (6/5)⁶ ≈ 2.986`. The larger step `1/5` does not work (`(5/4)⁵ ≈ 3.05`).
  `natCast` literals do not unfold by `show`; chain `natCast_succ` (`natCast 6 = natCast 5 + 1 := natCast_succ 5`).
  `repeat rw [← natCast_mul]` closes `natCast 5 * … = natCast 15625` by itself (a trailing `rfl` errors).
- **`exp_exp_minus_exp_strictly_increasing`** is the 2026-10-26 review's scratch proof, as written;
  `ExpExpNotInEML1` now imports `MachLib.Ring`.
- **The u pair moves no theorem's class (both were trusted) and is not free.** `u_le_inv_two_pow_52` moved above them;
  their proofs bring `divR`, `div_def`, `mul_inv`, `zero_ne_one_ax` into footprints that held `u_lt_one` alone.
  **54 claims in `tools/claim_audit/claims.json` pin those footprints with `axioms_exact`** and failed the claim audit
  until re-pinned. Each change was checked to be exactly "the two left, only axioms of their proofs entered". The
  sqrt and exp conversions touched no claim.
- **The u pair narrows what 87 footprints say (review F5, owner's ruling U1's direction).** Theorems whose proofs use
  only `u < 1` now show the binary64-specific `u ≤ 2⁻⁵²` in `#print axioms`. Read them as binary64's. The f32 path
  is parameterised over the unit (`RoundsW`) and never touches this `u`.
- **A forbid on a name that becomes a theorem goes silent (review F2).** Five geometry claims forbade
  `sqrt_neg_zero` as the sqrt-totalisation firewall; after the conversion it can never appear in a footprint, and the
  claim audit does not check that a forbidden name is still an axiom. They now also forbid `sqrt_le_of_le_sq`, which
  every derivation of the convention uses. Before converting an axiom, grep `claims.json` for it in `forbid_axioms*`.
- **After merge, IN THIS ORDER (review F6):** (1) forge's `reproduce/verify_grounding.py` need-sets must accept
  `u_le_inv_two_pow_52` in place of `u_lt_one`/`u_le_half` BEFORE `~/monogate/machlib` moves -- forge's CI links that
  checkout as `../machlib`, and the strict need-sets fail 54 of 73 certificates on this branch (review F1);
  (2) stamp, PR, CI green, `--no-ff` merge; (3) pull and rebuild `~/monogate/machlib`; (4) retire monogate-lean's
  witnesses for `u_lt_one`/`u_le_half` (as `tanh_zero`'s, 76835b9); (5) re-pin monogate.org's lean_claims to the
  merge commit; (6) redeploy machlib.org (site figures moved); (7) tighten forge's need-sets to the new axiom only.
  Done 2026-11-25: (1) forge `4d20298e`; (2) PR #16, merge `42d2a607`; (3) built, 833 jobs; (4) monogate-lean
  `adf71e6`; (5) monogate `b036daef`, claims GREEN 78/203; (6) the owner's; (7) lands with forge's re-record, below.
- **The list missed one: pulling `~/monogate/machlib` moves forge's `machlib_sources` binding.** Forge's full suite then
  fails 13 tests (verification index, evidence delta, clean-clone rebuild, nine publication tests): every kernel's
  `source_contracts[lean]` reads NOT_ESTABLISHED until forge re-records against the new MachLib master, by the
  owner's 2026-10-28 ruling (forge `docs/platforms/RULINGS.md`; never against an unmerged branch):
  `gen_lean_visible_names.py`, `proof_discharge --check` then `--write-baseline`, `verification-index --write`,
  `vectors --write`, `target_model_report --write`, full suite. Any change to MachLib's sources needs it.

## The implicit-function axiom was false (2026-10-27)

- **`hasDerivAt_implicit` and `hasDerivAt_implicit_local` asked nothing of the curve `yc` but the curve identity**, so a
  `yc` that jumps between solution branches still got a derivative. From the old statement and four `HasDerivAt2` rules
  Lean derives `False` (`BivariateImplicitControls.implicit_without_continuity_inconsistent`, the old statement taken as
  a hypothesis); `monogate-lean` refutes it in Mathlib's `ℝ` independently (`old_implicit_statement_false`). The old
  `khovanskii_rolle_count_curve` STATEMENT was false too (`old_curve_count_false`: two zeros against a bound of one), from
  the `HasDerivAt2` rules alone, so the repair had to add a hypothesis downstream, not only to the axiom.
- **Both axioms take `ContinuousAt yc x` now**, and 110 theorem statements in the two-exp arc gained `hcont` (scripted:
  one binder before each curve-identity binder `hid`, guarded by the interval of the `hfy` binder before it, and one
  argument at each call site). The explicit curves discharge it from their own derivative (`hasDerivAt_continuousAt`;
  `continuousAt_const_sub` for the line `c − x`). None of the affected theorems was a registered claim.
- **Then witnessed, and trusted on the owner's approval**: `HasDerivAt2` (read as Mathlib's `HasFDerivAt` of
  `(a, b) ↦ f a b`), its rules, the implicit derivative, and `floor` (`Int.floor` cast to `ℝ`) with its three laws. The
  owner approved fifteen; the independent review found two of them derivable, and on the owner's ruling
  `HasDerivAt2_sub` (from `_add`, `_mul`, `_const`) and the global `hasDerivAt_implicit` (from `_local` on `(x − 1, x + 1)`)
  are theorems instead. Thirteen trusted; trusted 143 -> 156, pinned 212 -> 210; conditional 327 -> 128. Rulings in
  `docs/machsig/OWNER_RULINGS_2026-10-27_implicit.md`; witnesses in `monogate-lean/MonogateEML/MachLibRealModelBivariate.lean`.
- **An axiom about "the solution", "the inverse" or "the curve" must say WHICH one** (continuity, uniqueness, a branch),
  or it can be fed a bad one. Nothing inside MachLib would have found this: the opaque `HasDerivAt2` hides it. The Mathlib
  witness attempt did, at once, which is the case for witnessing an axiom before trusting it, not after.
- **The same flaw, twice more, found by that day's independent review.** `Forge.lean`'s "bridge" axioms
  `interval_scale_unit_lit_le` (`0 < k → 0 < k → k ≤ 1`: its "k ≤ 1" hypothesis repeated `0 < k`) and
  `interval_weight_sum_le` (`j + k ≤ 1` from `j, k ≤ 1`) were false; each docstring said the emitter would check the
  real condition first. Removed on the owner's ruling (a separate change): `interval_add_scale` takes `j + k ≤ 1`, and the
  two `ForgeTest` theorems prove their literal facts (`0.5 ≤ 1` by `realOfScientific_le_of_nat`, `0.5 + 0.5 = 1` by
  `mach_decimal_ofnat`). `ForgeBridgeControls` refutes all three old statements (the old `interval_add_scale` was
  false too: `1·1 + 1·1 ≤ 1`). Pinned 210 -> 208, conditional 128 -> 125. **A condition in a docstring is not in the
  type.**
- **Still conditional:** `eml_tree_analytic_on_interval` (22; its witness needs a Mathlib model of `EMLTree` in
  `monogate-lean`), `HasDerivAt_sqrt` (20), the decimal `log`/`exp` bounds, `pi_upper_bound`, and the two derivable
  axioms named above.

## Fixed-point forward error over integer words (2026-10-30)

`MachLib/FixedPointNet.lean` and `MachLib/FixedPointNetInterval.lean`, written for the owner's neural-feasibility study
(monogate-research `exploration/neural/`, which holds the concrete network: weights stay out of MachLib). Lemmas only.

- **Why a sibling of `FxExpr`, not a new constructor:** `FxExpr` has no `max`, charges a step on every add (hardware adds
  are exact) and takes truncation as a hypothesis. A constructor would restate pinned declarations.
- **The evaluator is `Int`, and `floor` is not used.** `floor` is an axiom on `Real` with no integrality law, so `qtrunc`
  cannot reach a word without a new axiom. `(m * a) / 65536` on `Int` IS floor, and its residue is an integer fact. So
  `fxnet_eps` rests on field and order axioms only, and the evaluator can be run against an RTL simulation.
- **Words only.** Everything quantifies over `Int` inputs. Nothing is claimed between words, and nothing is about an RTL.
- **`check` needs an affine form, not plain intervals:** a unit whose sign is fixed on a box is exactly affine, so it
  cancels against an affine law exactly. It is closed by `decide +kernel` (no `native_decide`): the study's 2-8-1 network
  takes about 75 s and 10 GB under `tools/capped_lean.sh`. `false` proves nothing. It cannot terminate at `T = 0` when a
  kink line crosses the box, because the line never resolves: prove that case directly.

## Forge's certificate checker: `CertCheck` (2026-12-04, branch `lc-thermal-settle`)

`MachLib/CertCheck/` re-decides Forge's piecewise fixed-point error certificate for thermal_settle (Forge's
`docs/platforms/LEAN_CHECKER_PLAN.md`, RULINGS LC1/LC2): a computable checker (`Core`), its soundness (`Rules`, `Cover`),
`exp` bounded by computation (`ExpBounds`), a specimen (`Specimen`), and the certificate as data (`ThermalSettle`).
Read the module docstrings; this is a pointer. Four things a reader needs first:
- **`ThermalSettle.lean` is GENERATED** by Forge's `tools/scripts/kernel_certificate_lean.py` and pinned there by sha256.
  Never edit it; regenerate. Its 94 `decide +kernel` theorems re-run on every `lake build` (about 5 s, 1.7 GB).
- **Numbers are `Int`s at scale `2^-1088`**, because a certificate's `neg` steps claim `5e-324 = 2^-1074`; a coarser
  scale reads them rounded. `exp` is 128 squarings of the tangent line (`one_add_le_exp_of_mvt`, not the axiom
  `one_add_le_exp`, which Forge's policy does not admit), not a series.
- **The specimen rests on `sup_exists`** (through `archimedean`): fine here, but Forge's axiom policy does not register
  it, so Forge reads the specimen BLOCKED. The main theorem's 45 axioms read CONDITIONAL, clean there.
- **Traps met:** `cases h` on `some (sqHi 128 _) = some h` hits max recursion (it unfolds the squarings; use
  `Option.some.inj`); a long list literal (hundreds of `Int`s) times out in ELABORATION (`synthesize pending MVars`),
  so pack data into one `Nat` literal and unpack it in the kernel; a control built one unit below an upper bound of a
  requirement can be rightly ACCEPTED -- build controls below a LOWER bound.
- **L1a, the RTL's reciprocal meets its contracts (2026-12-04, branch `l1a-reciprocal`; Forge RULINGS LC4).**
  `RecipN` is `eml_reciprocal`'s C twin as two's-complement bit patterns in `Nat` (kernel GMP primitives, powers of two
  as literals), equal to the twin on all 5,898,241 contract words by hash; `RecipNSound` proves once what a `true` from
  `rangeN` means (`recipR_meets`, field axioms only); the 256 run files and `RecipRuns.lean` are GENERATED by
  `tools/certcheck/recip_runs.py`, ignored by git and outside the default build -- generate, then `lake build
  MachLib.CertCheck.RecipRuns` 8 files at a time (68.6 CPU-min, 8 min wall, 3.45 GB per process).
  `thermal_settle_certificate_rtl_recip` is the certificate with `R := recipR` and its contracts discharged: the same
  45 axioms as `thermal_settle_certificate`; the exp contracts (L1b) remain a hypothesis. **Traps:** `Recip.lean`'s
  `Int` form costs 5 ms and 1.3 MB a word in the kernel (`Int` ops unfold through matches; `(2:Int)^n` recurses);
  one theorem over many words slows and grows (65,536 words: 50 s, 9 GB), and each decided theorem keeps about 22 MB,
  so decide about 180 words per theorem in files of 128; plain `decide` on `2^1019`-sized `Int`s overflows the
  elaborator's recursion -- use `decide +kernel`.
- **L1b, the RTL's exp unit (2026-12-04, same branch; LC5).** `ExpUnitN` is `eml_exp_unit`'s twin as `Nat` patterns
  (its two tables packed into one literal each), equal to the twin on all 16,777,216 words by hash. `ExpWalk` checks
  a run of words carrying an enclosure of `exp`: ExpBounds' squarings once at the first word and once for
  `exp(2^-16)`, then one floored and one ceiled product per word (`exp_add`); `ExpWalkSound` proves it (`walkR_sound`).
  `tools/certcheck/exp_runs.py` GENERATES 39 run files over the 19 segments where the covering contracts are constant
  (2.0 CPU-min), `ExpRuns.lean` (the ten exp contracts, 44 axioms, all among the certificate's 45) and
  `RtlCertificate.lean`: `thermal_settle_certificate_rtl`, the certificate for the RTL's two modules with NO module
  hypothesis. The contracts' bounds are the measured suprema rounded up to binary64: the tightest word (-31809)
  clears by 8.3e-17 of its bound, so enclosures must be far tighter than an ulp -- these are about 2^-131.
- **The module-free corpus (2026-12-07, branch `lc7-corpus`; Forge RULINGS LC7, `LEAN_CHECKER_CORPUS_PLAN.md`).**
  `Corpus.lean` is a second checker beside `Core`'s, for kernels with no arithmetic module: `KTree` (`var`, `const`,
  `add`, `sub`, `neg`, `mul`, `sq`) at any `Qn.16` (the format's words `[wlo, whi]` a parameter), Core's numbers,
  `Enc` and var/neg/mul steps reused, four new rules proved sound, `kcertificate_sound` for a whole piecewise
  certificate. A constant is its held word and its true value `n / d` (the source's decimal), compared exactly as
  integers. `Corpus/K_<function>_<digest8>.lean` and `CorpusAll.lean` are GENERATED by Forge's
  `tools/scripts/kernel_certificate_corpus_lean.py` from Forge's G0 files; never edit them. They are ignored by git
  and OUTSIDE the default build (`.gitignore`, `scripts/check_aggregator.sh`): not for cost (all 86: 1.2 CPU-minutes,
  2.4 GB per process at most) but because 992 of their 1,422 theorems are controls (wrong claims, refused), which
  the theorem ledger would count. `Corpus.lean` itself is in the aggregator. Forge's `kernel_certificate_corpus_verdict.py run`
  writes them, re-decides them and records each instance's sha256. **Traps:** a square is ONE child (`.sq`), so
  anything that counts tree positions for `withClaim` must count its operand once (Forge's generator did not, at
  first: six controls lowered the wrong node and were rightly accepted); `withClaim` must follow `KPiece` in the file
  (a structure update needs the structure).
- **The corpus over Lean's rationals (2026-12-08, branch `lc7-corpus`; Forge RULINGS LC8, "Route Q").**
  `CorpusQ.lean` proves the SAME checker sound over Lean core's `Rat`: `scQ`/`sc2Q`/`mantQ` (a number's and a word's
  values), `kexactQ` (the exact value, each constant `n / d`), every step's soundness again, `kcertificate_sound_q`
  with `kcertificate_sound`'s hypotheses. It rests on `propext`, `Classical.choice` and `Quot.sound` only: MachLib's
  `Real` and its 28 laws drop out, because every value these kernels compute is rational. Everything integer-only
  (`KTree`, `kword`, the checker, `KNoOverflow`, `kcovers_sound`) is reused unchanged, so an instance's decided facts
  serve both theorems (`certificate`, `certificate_q`). **Proof style, and its trap:** core's `grind` closes the linear
  and ring steps over `Rat` (casts from `Int` included) but NOT a product's sign: give it `Rat.mul_nonneg` on factors
  of known sign (`prod_bound`: four products give `|X d| <= M e`), then `grind`. Never leave a `∀` hypothesis in
  context when calling `grind`: it instantiates it as a lemma and blows the goal up (the constant step's first
  draft). Inside `namespace MachLib.Real`, name core lemmas `Rat.le_trans` etc. in full: the bare names are MachLib's
  `Real` ones.

## The one-query residue was false (2026-11-16)

- **`OneQueryLevelSetResidue` sat in the open column and was false.** Its bounded half asked EVERY one-query term for a
  finite list holding its level set on a window, and a one-query term can be constant: `constOneQuery c` is
  `0 · F(x) + c`, one `F` node, value `c` at every real. `not_oneQueryBoundedLevelFinite` and
  `not_oneQueryLevelSetResidue` (`EMLOneQueryResidueRepair`) use the field and order axioms alone; the same module with
  multiplier `1` instead of `0` fails to compile. So `OneQueryLevelSet`'s `reduced` row rested on a false statement, and
  the ledger gate could not see it: it checks that the cited theorem concludes the row and assumes the residue, never
  that the residue can hold.
- **The repair comes from the reduction's own proof.** Its last branch consults the bounded half only after both tails
  have missed the level. `OneQueryBoundedLevelFiniteOffTails` takes those two facts as hypotheses,
  `OneQueryLevelSetResidue'` is `OneQueryTailRigidity ∧ OneQueryBoundedLevelFiniteOffTails`, and
  `oneQueryLevelSet_of_residue'` is the same proof. Neither half is proved. The module was supplied by the owner.
- **Ledger:** `OneQueryLevelSetResidue` refuted, `OneQueryLevelSetResidue'` open, `OneQueryLevelSet` reduced to it --
  25 rows, 7 open, 4 distinct, as before. The old definition and `oneQueryLevelSet_of_residue` stay, unchanged: deleting
  or restating a watched theorem fails gate 14 until a reviewed rebaseline. Their docstrings now say refuted and vacuous,
  and `tools/hypothesis_baseline.json` lists the old residue under `_refuted_statements`.
- **Found while writing problem statements for outside readers**: the agent writing up this row tried the cheapest term
  first. The module's docstring had called this half "the easy half" and "assembly rather than discovery". **Try a
  residue on a constant term before calling any half of it cheap, and remember that no gate checks a `reduced` row's
  residue can hold.**

## The envelope and the tower, on paper by citation (2026-11-16)

- **Kaiser–Speissegger (arXiv:1708.04496, §2) appears to settle two of the then four open obligations on paper**: the
  `DecayFloor`/`EmlGermApproach`/`GrowthEnvelope` cycle (`k = j` for the decay form, `j + 1` for the other two) and
  `TowerLowerBound` (level ≤ exponential height ≤ depth). It is a reading only: no specialist has confirmed it, nothing
  is formalised, and **the ledger does not move**. The steps, the citations and what stays open (the sharp value
  `j − 2`) are in `exploration/kaiser_speissegger_route_2026_11_16.md`.
- **Read that note before sending any germ-approach draft.** `exploration/germ_approach_*` now open with a banner.
- **No hardware claim follows from the tower.** It bounds exact trees, not fixed-point kernels, and in float64 the
  height-5 tower overflows for `x > −0.4585` and the height-6 tower everywhere.

## `BoundedGermTranscendence` discharged (2026-11-24)

- **`boundedGermTranscendence_holds : BoundedGermTranscendence`** (`MachLib/EMLBoundedGermTranscendence.lean`), no
  `sorryAx`, 49 axioms, every one in `trustedFootprint`; the module adds none. Open obligations 4 → 3. Specimen
  `boundedGermTranscendence_inv_x` supplies every hypothesis at `S = 1/x`; `constant_germ_is_algebraic` already showed
  the conclusion fails without nonconstancy, so neither side is vacuous.
- **The route was in the corpus, unread.** Lowest terms (`exists_irred_not_dividing`); a bounded polynomial is
  eventually constant (`pev_evConst_of_bounded`, new), so a bounded nonconstant `S` has a genuine irreducible pole `q`;
  then by the sign of `S` (`ratGerm_eventual_sign`): negative, `log` totalises away and `germ_relation_impossible`
  refutes `ProperRel S (Ls ++ [A])`; positive, `expand_shift` (new; Horner in `E + L`, no binomial coefficients)
  rewrites the relation in powers of `log S` with top coefficient `pev A`, and `no_proper_cleared_relation` refutes it.
  The corpus had read `no_proper_cleared_relation` only as route B's endpoint, and `what_is_proven` called the
  obligation "out of reach of every instrument in this library" because every GROWTH instrument fails on a bounded
  `S`. The pole theorems count poles, not growth. A research agent found the route on 2026-11-16; the proof was built
  and checked on 2026-11-24.
- **Not checked:** whether `OneQueryLevelSet`'s degree-1 fragment (`EMLOneQueryMobius`, `FbasisRootUnique`) or
  anything else that waited on this now follows. Nothing in Lean took it as a hypothesis.

## Where the content comes from

Self-contained. EML semantics live in `MachLib/SinNotInEML.lean` (the `EMLTree` type and `eval`);
the forward-error certifier is documented in `foundations/docs/forward_error_certifier.md`; the
authoritative claim inventory is **`foundations/docs/what_is_proven.md`**.

## How to run the gates

**All seven run from `foundations/`, not the repo root** (this is what CI does):

```bash
cd foundations
lake build                                     # 848 jobs, ~3 s warm
bash scripts/check_aggregator.sh               # every module reachable
bash scripts/check_consistency_model.sh        # flagship closure has an external ℤ-model
bash scripts/check_discovered_compiles.sh 4    # every Forge @verify file on disk still compiles (~1 min)
lake env lean AxiomLedger.lean                 # "202 axioms pinned; 112 headline footprints ⊆ trusted (156)"
python3 tools/claim_audit/claim_audit.py       # "all 579 claims resolve against #print axioms"
bash tools/check_obligations.sh                # EMLDepthTameness's open/discharged rows ↔ the corpus
```

`python3 tools/witness_audit.py` is the newest **measurement harness** and is likewise **not** a CI
gate. It reports every registered claim-theorem that takes hypotheses and is referenced nowhere else
in `MachLib/` — i.e. nobody has ever supplied its hypotheses. That is the one signal that was present
and unread when `positive_branch_impossible` was vacuous: it had no caller and no specimen. The
baseline is pinned as a **set** (`tools/witness_baseline.json`, 65 entries), not a count, so the
ratchet turns one way — a new entry fails, a witnessed one must be removed. It carries two convict
specimens of its own. Read its scope note before trusting it: no-caller is not a defect on its own,
and it cannot see vacuity, only drift.

> **It counted PROSE as an instantiation until 2026-09-06, and its own motivating example was one
> of the false positives.** `corpus_text()` concatenated the `.lean` files raw, so a theorem was
> "witnessed" if its name appeared anywhere at all — and this corpus cross-references itself in
> docstrings constantly. Stripping comments moved the true count from 35 to **65**:
> **30 registered capstones had no code use whatever**, among them `positive_branch_impossible`,
> which appears 17 times in `MachLib/` as one declaration and sixteen comments. The audit built
> after that theorem was found vacuous was being satisfied by the prose written about it.
> The baseline was re-set **once** for the instrument fix, every added entry annotated
> `prose-only`; the ratchet turns one way from there. Found because a docstring cross-reference in
> an unrelated commit flipped a capstone to "witnessed", and ratcheting it down would have
> recorded an instantiation that does not exist.

`python3 tools/hypothesis_audit.py` is `witness_audit`'s **mirror**, and also not a CI gate. Where
the witness audit finds *capstones nobody instantiates* (a conclusion with no consumer), this finds
**propositions consumed as hypotheses that nothing ever concludes** — a premise with no producer.
Both are "conditional theorem, unvalidated"; only one had a harness until 2026-08-27, when
`ValueGapBound` was introduced, taken as a hypothesis by two theorems, and satisfied by nothing at
any depth. **A Prop with consumers and no producers is not exercised; it is assumed** — and that is
the easy half to miss, because the consumers make it look exercised. Baseline
`tools/hypothesis_baseline.json`, 40 entries, a **set** not a count. Read its triage note before
trusting a hit: most entries are correct (named open obligations belong there, and definitional
predicates like `Lipschitz` are supplied from outside rather than proved). What to watch for is a new
name that is *neither*.

`python3 tools/absence_audit.py` closes the gap this file names two paragraphs down: the claim
auditor *"is structurally blind to a claim about a theorem that does not [exist]"*, and
`check_obligations.sh` covers **one** case of that. The general shape — *"these lemmas do not exist
here"*, *"the existing machinery cannot answer this"* — was checked by nothing and **decays
silently**: someone adds the thing, and the sentence saying it is missing keeps reading as true.

**An instrument that cannot tell its subject from prose ABOUT its subject.** The headline theorem
count was `grep -hcE '^ *theorem '`, and **47 of the lines it counted were docstring sentences** that
wrapped so the word `theorem` landed at the start of a line (`theorem applies. Each conditional…`).
Core 7 709 → **7 662**; `Discovered/` unchanged at 720, because generated files have no prose. It
was wrong for as long as it existed and was found only because a docstring edit made the corpus
appear to gain a theorem nobody proved. `tools/count_theorems.py` strips block comments first;
gate 25 keeps it honest. Sibling of the `sorry`-grep lesson in Forge: **before trusting a count,
ask what else matches the pattern.** And ask what the pattern MISSES: on 2026-10-10 the theorem ledger
showed the stripped count 1 308 short as well, so it is a lint now and the ledger is the count.

**Free text sitting next to a machine-checked structure is unchecked, and drifts.** Two instances
now, both closed by name gates. Gates 21-22 (`doc_theorem_names_check.py`): a ```lean fence in the
docs displaying a theorem that never existed. Gates 23-24 (`disclosure_names_check.py`):
`AxiomLedger.lean`'s `disclosedTrusted` strings named **ten** eps constants a 2026-07-22 erratum had
deleted the same day, and described the repaired axioms as *unconditional* when all ten are now
domain-restricted. The Lean-side `run_cmd` checked the disclosed **axioms** were trusted and
load-bearing; nothing read the **sentences**. When you add a checked list whose rows carry prose,
assume the prose is unchecked until you find the gate that reads it.

It registers each absence claim with **something that could falsify it** (`tools/absence_claims.json`,
15 entries) and fails when that thing starts holding. Two check kinds, and the difference matters:

* **search** — a regex, for *"no such declaration"*;
* **probe** — a Lean snippet that must FAIL to compile, for *"no such tactic"*. A grep for
  `^syntax "linarith"` proves nobody *declared* it here; only compiling proves it is **unavailable**,
  which is what the gotcha actually claims, since a tactic can arrive from a dependency. `by_contra`,
  `conv_lhs` and `set`/`linarith`/`ring` are all registered this way and verified by compilation.

A probe that fails for the *wrong* reason is reported broken, not passing — a typo in a probe would
otherwise read exactly like the absence it was meant to establish. And a claim registered with
**neither** is `UNAVAILABLE`: an absence claim nothing can refute is not checked, merely written down.

Not a CI gate yet; five canaries including a control, and — more to the point — a **firing specimen
against a real defect**: run against this file's former *"`min` and `abs` do not exist"*, it reports
`NOW-FALSE, 2 hits`.

**It found three false claims in this file on its first pass** (`mul_lt_mul_of_pos_left`, `min`,
`abs` — all three exist, and the `min`/`abs` entry told the reader to hand-roll a replacement). An
unchecked absence claim is not merely stale; it costs work. Registering one *without* a falsifying
search is the anti-pattern the registry exists to discourage.

`lake env lean tools/sorry_audit.lean` is useful (`1 sorryAx`, allowlisted) but is **not** a CI gate,
and note its scope: it walks the **environment** after `import MachLib`, so it cannot see
`Discovered/`. Neither is `scripts/closerate.sh`, which is a *measurement* harness (close-rate,
79.9% at the last sweep), not pass/fail -- and not a proof count: "closed" means no `sorry` warning, with no
axiom audit, over files the theorem ledger cannot see. The CI gate set is exactly the seven above
(`.github/workflows/build-time.yml`).

Note what the last two gate, because it is *not* the same thing. The claim auditor pins prose to the
axiom footprint of a theorem that **exists**; it is structurally blind to a claim about a theorem
that does not — including "this obligation is still open". `check_obligations.sh` covers that one
case: it fails if a row says open and the corpus disagrees, or says discharged and the cited theorem
does not conclude the proposition. Neither gate can tell you a claim with no registered theorem
behind it is missing — registration is still a human act.

## Gotchas

- **A toolchain bump starts with STEP 0, and a grade change needs a seal** (`BUMP_PLAN.md` Amendment 7).
  Run `tools/migration/checkpoint.py --label <pin>-rN --same-pin --freeze` first, then compare the bump
  against THAT capture (current: `snapshots/v4.32.2-r3/`, 2026-11-27; r2 before it). `--compare-to` an old baseline reads months of
  proof work as toolchain drift.
- **`lean4lean <target>` matches by PREFIX and starts every match at once.** `lean4lean MachLib` replays the
  whole library in one process: 87 GB on 2026-10-21, and the box's OOM kill took VS Code with it.
  `LEAN_NUM_THREADS` does not bound it. Use `check_lean4lean_replay.py` (one module per process, 8 GB cap
  each), and run any other heavy Lean job under `tools/capped_lean.sh`.

- **The kernel watch rewrites its record when run plainly** (`foundations/tools/migration/watch_kernel_support.py`
  writes `watch_state.json`). To look without re-recording, pass `--out FILE`. CI does exactly that every Monday
  (`.github/workflows/kernel-watch.yml`) and `check_watch_record.py` fails the run when anything but the timestamp
  moved: a red kernel-watch run means "read what moved, re-run without `--out`, commit the record with a
  MIGRATION_LOG line", not "fix CI". `walk-freshness.yml` goes red too once the watch has not passed in 8 days.

- **Gate 14 (`machsig-trust`, live since the step-7 landing, 2026-10-14) has its own landing rules.** Read
  `foundations/docs/machsig/GATE14_REPAIR.md` before touching `tools/machsig/trust_baseline.json`.
  - **A baseline change reaches master as ONE stamp, reported NET from the last reviewed baseline.** Only a
    MERGE commit (`git merge --no-ff`) or the step-7 landing locks a reviewed baseline in. A stamp on a plain
    commit (a fast-forward, a direct push) passes as HEAD but is never a reference. A second fast-forwarded
    stamp must therefore report from the last MERGED baseline. Two chained stamps stay red on every run.
  - **`check_all.sh` lists `machsig-trust` as UNAVAILABLE when the gate prints `MACHSIG-TRUST ADVISORY`.**
    That happens with no main-line ref (`origin/master`/`master`/...), or one older than the landing. Fetch,
    then re-run. That run is not green.
  - **Never `--update` and commit to make it pass.** `--update` writes an UNREVIEWED baseline, which the gate
    refuses. A rebaseline needs a transition report and a review (`transition.py`, the stamp's `review` block).

- **The theorem ledger (`foundations/tools/theorem_ledger/`, 2026-10-10) learned four things the hard way.**
  - **Lean v4.32's `native_decide` leaves no `Lean.ofReduceBool` in a footprint.** `Lean.Meta.nativeEqTrue` adds
    an axiom per use, `<decl>._native.native_decide.ax_N_M : e = true`. A compiler-trust test that names only
    `ofReduceBool`/`ofReduceNat`/`trustCompiler` files a native_decide proof under "undeclared axiom" at best;
    the ledger matches the `_native` axiom too, and its fixture proves it.
  - **`AxiomLedger.isCompilerArtifact` is a substring test written for AXIOM names.** On every declaration it
    drops seven hand-written ones (`geomSum_closed`, `eml_closed_under_deriv`: `_closed`). The ledger applies it
    to axioms only, as `liveAxioms` does.
  - **`_private` is not a mark of generated code**: `private theorem foo` is `_private.M.0.foo`, and 1 090 of
    the ledger's theorems are private. The ledger excludes by Lean's own predicates plus "no source range"
    (`findDeclarationRangesCore?`), which is what catches `ctorIdx`, `ofNat`, `noConfusionType` and the
    `brecOn` of an inductive predicate (a theorem); `diagnostics` prints where the two criteria disagree.
  - **Imported footprints come from the `.olean`.** v4.32's `collectAxioms` reads a per-module table written
    when the module compiled, so the ledger runs `lake build` first and refuses to count on a red build.
- **`clamp` IS `max lo (min x hi)`, and that changed on 2026-09-22.** It was `min (max x lo) hi`,
  and its docstring said it matched "the Forge emission exactly" — which was the problem: the EML
  language reference defines `clamp(x, lo, hi)` as `max(lo, min(x, hi))`, the Forge HDL and proof
  backends were nesting it the other way, and MachLib had copied the wrong one. The two agree on
  every well-formed clamp and differ on `lo > hi`, where this one returns `lo` for every `x` and
  the old one returned `hi`.
  - **The hypothesis MOVED, it did not go away**: `clamp_le_hi` now takes `(h : lo ≤ hi)` — an
    inverted band returns `lo`, which is above `hi` — and `lo_le_clamp` is unconditional. Four call
    sites had to swap it (`OperatorBasisGeneral`, `FixedPointCertifier`, `AntiWindupPITracking`,
    and `OperatorClamp3.clamp_abs_le`, which had used the unconditional ceiling).
  - Fallout was mechanical and is worth knowing for the next order change: every proof that
    `unfold clamp`s sees the operations in the other order, so `clamp_add_const` rewrites `min`
    first, `clamp_mono` needs `max_mono_right` instead of `min_mono_left`-outermost,
    `clamp_eq_self` needs `max_eq_right_of_le`, and `clamp_lipschitz` needs `max_comm` (added to
    `FixedPoint.lean`, from the `lt_total` axiom — **no new axiom**) because `max_lipschitz` varies
    the FIRST argument and `clamp` now varies the second. `lake build` green at 821 jobs.
  - **Nothing in `Discovered/` mentions `clamp`**, so the generated Forge sub-corpus needed no
    regeneration; `check_discovered_compiles.sh` stayed at 290 of 292.
  - Counts moved with it: core theorems 7 870 → 7 873, lines 255 093 → 255 170. `prose-counts`
    catches that, and the four prose copies were updated in the same change.

- **SEARCH BEFORE YOU PRICE: state the goal, run `exact?`, and only then decide a lemma is
  missing.** Core Lean's library search works on this corpus and costs almost nothing. Measured
  2026-09-12 through `tools/capped_lean.sh`, from a scratch file importing only `import MachLib`
  (the whole aggregator): about 1.5 s wall and under 2 GB peak RSS per file. From a bare statement
  of the goal it returned `iterate_affine_bound` and `smoothstep_le_one` — both recorded below as
  lemmas that existed while their work was priced as new mathematics — and `mul_lt_mul_left_helper`
  (`SinNotInEMLDepth2Sweep`), a second lemma with the content of `mul_lt_mul_of_pos_left` under
  another name. Its negative control fails as it should (`c * a < c * b` without `0 < c` is not
  closed). Paste the `Try this` term; never commit `exact?` itself.
  **It does not replace the term-mismatch check further down.** The `smoothstep_le_one` goal
  spelt `3.0 - 2.0 * s` is NOT found, and `exact-search-term-mismatch` in `tools/absence_claims.json`
  fires if that ever changes. It also searches only what is imported: nothing unreachable from
  `MachLib.lean`, nothing in `Discovered/`.
- **`lake` from `foundations/`.** From the repo root it silently resolves the wrong toolchain (v4.14).
- **`lake env lean` cannot EVALUATE `expm1`; `lake lean` can.** Only `lake build` and `lake lean <file>` load
  `CertcomLibm`'s shared library. A file run under `lake env lean` that evaluates a call reaching `Certcom.floatExpm1` (the
  runtime `sinh` or `tanh` over `leanPrims`, by `#eval` or `native_decide`) aborts with exit 134, "Could not find native
  implementation of external declaration 'Certcom.floatExpm1'" (measured 2026-09-15). Elaborating, `#print axioms`, and
  evaluating anything that never calls it (`stdI1 leanPrims .cosh`) still work: the interpreter resolves an extern only
  when it is called.
- **Stale `.olean`s.** `lake env lean Foo.lean` typechecks against *old* dependencies; run
  `lake build MachLib.Foo` first or `#print axioms` will report unknown constants.
- **A new module must be REACHABLE from `MachLib.lean`** or it is never built and never gated.
  Being imported by a sibling is **not** enough — an island of mutually-importing modules is
  unreachable. `check_aggregator.sh` does a real transitive closure (**842 of 1107 reachable**).
- **`open Real` shadows `max`** — write `Nat.max`, and feed `omega` the `Nat.le_max_*` lemmas.
- **`set`, `linarith`, `ring` do not exist here.** Use `mach_ring` / `mach_mpoly`.
- **`by_contra` does not exist here either** — reach for the contrapositive lemma instead
  (`Real.mul_left_cancel`, `Pdvd_of_peq`, …). It is gated by its own compile probe,
  `by-contra-absent` in `tools/absence_claims.json`, and it has still cost a compile three times.
  The failure is **not** a missing check, it is not consulting one that already exists: read the
  absence registry before reaching for a tactic.
  (Kept as a separate bullet on purpose — the line above is the literal anchor of
  `claudemd-tactics-absent`, and rewording it edits the guard rather than the claim.)
- **Keep coefficients symbolic.** `mach_mpoly` times out on `16·P²` and proves `(c·c)·(a·a)` instantly.
- **EVERY INSTRUMENT MUST BE SHOWN CAPABLE OF BOTH VERDICTS BEFORE EITHER IS READ.** One rule, two
  halves, and it covers every failure this corpus has paid for:
  * **positive control** — run the pattern against a line you *know* matches before believing
    "zero matches". A pattern that cannot match returns exactly what a true absence returns:
    `PIrred \[` can never match `PIrred ([0, 1] : List Real)`, and a `ugrep`-rejected backreference
    prints nothing at all.
  * **negative control** — feed the checker a known-bad input; if it passes, the run is worthless.
    This is what `sorry_audit.lean`'s allowlisted RED skeleton *is*, and what
    `check_aggregator.sh --selftest`'s canaries are.

  Instruments that can only return one value: an errored grep, a `lake build` over a
  heredoc-gutted docstring, a launcher exiting 0 while `GATE_RC=127`, a seed grid reported as a
  census, a cut-off reported as a property of the object. Same defect, five costumes.
- **Never chain a measurement to the commit that quotes it.** `measure && git commit -F-` puts the
  number in the message from *expectation*, and verifies it afterwards or not at all. It was correct
  three times running on 2026-09-01, which is what makes it a habit rather than an obvious error.
  Measure, **read the output**, then commit as a separate command — the same rule as gate-then-act,
  turned on the commit message.
- **A green gate line is a claim about the gate's SCOPE, not about your theorem.** `witness_audit.py`
  cannot examine a theorem concluding `False` **by design** (an unsatisfiable hypothesis set is its
  content), and it prints how many it cannot examine (61) rather than leaving `OK` to read as coverage.
  That count is a report, **not an exclusion from the ratchet**: `main()` never subtracts the class, so a
  `False`-concluding capstone with no caller is pinned in `tools/witness_baseline.json` like any other
  (`positive_branch_impossible` and `abs_exact_inconsistent_with_unrestricted_forms` both are). Check
  your theorem is in the class a gate examines before citing it.
- **DO NOT EDIT THE TREE DURING A GATE RUN — and the freeze you can see is not the only one.**
  `check_all.sh` fingerprints `git status --porcelain | sha1sum`: a NAME-and-STATUS list.
  `claim_audit.py` keeps its **own, stricter** fingerprint that also hashes the **CONTENTS** of every
  dirty file — added 2026-08-23 for exactly the case the weaker one misses, and pinned by its
  canary 14. So editing an **already-dirty** file mid-run leaves the porcelain hash **byte-identical**
  while the audit's moves, and the audit returns **rc 2** (UNAVAILABLE, never a pass) while still
  printing its green `CLAIM-AUDIT PASS` line. `check_all.sh` then reports
  *"gates green, but 1 could not run — treat as UNKNOWN, not PASS"* and the whole ~25-minute run is
  void. Cost one full run on 2026-09-07, and the reasoning that lost it was *careful*: the porcelain
  fingerprint was checked before and after the edit and was genuinely unchanged. **Verifying the
  weaker of two guards does not license the edit.** Wait for `GATE_RC`, then edit.
- **`cmd | head; echo $?` reports `head`'s status.** Live instance 2026-08-31: a grep that matched
  nothing reported `rc=0` inside the very check meant to settle whether it matched. Use
  `${PIPESTATUS[0]}`, or redirect to a file and test that.
- **Write files with a QUOTED heredoc (`<<'EOF'`).** Unquoted, bash executes every backticked token
  in the body, so a Lean docstring lands with **every backticked name deleted** — and `lake build`
  passes anyway, because Lean does not read docstring content. Pass paths via `export VAR` +
  `os.environ`, never by interpolating into the body. After a heredoc write, read back the
  *docstring*, not just the part the compiler checks.
- **Deep `rfl` needs `set_option maxRecDepth`** (29 M-node terms check fine at 40 000 000).
- **Axiom-absence claims must be read off `#print axioms`, never a name-grep** — `exp_gt_one_plus_self`
  and `exp_tangent_line_strict` are the same content under two names.
- **`open MachLib.Real` + `open …AerospaceActuatorGuardBandRate (le_min …)` collide.** Both export a
  `le_min`; a bare `apply le_min` is then ambiguous. Qualify it. (This broke 5 `Applications/`
  modules for an unknown length of time — they were in an unreachable island, so no gate saw it.)
- **These order lemmas do NOT exist here**: `lt_or_ge`, `lt_trans`, `lt_irrefl`, `le_or_lt`,
  `add_lt_add_right`. The local idioms are `rcases lt_total`, `lt_of_lt_of_le … (le_of_lt …)`,
  `(ne_of_lt h) rfl`, `add_le_add_wit`, `add_lt_add_left`.
  (`mul_lt_mul_of_pos_left` **was on this list and does exist** —
  `WitnessResidualGrowthCompetitionNumeric`. Removed 2026-08-28; registered in
  `tools/absence_claims.json` so the remaining five are re-checked rather than trusted.)
- **A new module needs `open Real`** inside `namespace MachLib`, or `exp`/`log` are unknown.
- **Casing on a tree then applying a lemma with an implicit tree argument leaves a metavariable** —
  pass `(A := EMLTree.const c)` explicitly, or the shape-specific proof term fails to typecheck.
- **Forward references bite**: a theorem is only usable *below* its declaration in the same file.
- **`min`, `max` and `abs` DO exist** — `MachLib/Basic.lean`, under `namespace MachLib.Real`, and
  they are used (`abs` in `EMLFTranscendence`, `min` across `Applications/`). This entry previously
  read *"`min` and `abs` do not exist"* and told the reader to hand-roll `two_bound_witness` instead.
  **That was false and cost work**; it is the finding that motivated `tools/absence_audit.py`.
  `two_bound_witness` is still the right tool when you need a value strictly *below both* of two
  positives without a case split — which is a different job from `min`.
- **`mach_mpoly` stalls in `Lean.Meta.acLt` when nested `(1+1)` constants must be DISTRIBUTED over
  sums.** Four specimens pin it: nested `64` under pure commutativity is fine (1 s); the same
  constant in a degree-3 identity with subtractions dies (69 s at 4 000 000 heartbeats); the
  identical identity with `natCast` constants **completes in 1.9 s**; so does the flagship numeral
  obligation (2.3 s) that previously exhausted the same budget. So it is the encoding under
  distribution, not degree, not presentation, and not constants per se.
  **First try splitting the call**: keep each binomial product atomic (bind it to a variable) so no
  single call distributes two brackets — a degree-3 identity that died at 4 000 000 heartbeats
  closes as four ~1 s steps that way.
  **Otherwise:** write constants as `natCast N`; `mach_mpoly` then treats each as one atom and
  normalises fine, but cannot do their arithmetic — supply products via
  `rw [← natCast_mul]` (instant, `Nat` literal equality) *before* calling it.
- **`first | … | …` does not backtrack out of errors inside a nested `by` block** — only out of
  tactic failure. A branch whose `mach_mpoly` makes partial progress and then errors is committed
  to, not abandoned. Use explicit per-case bullets when the branches are genuinely different proofs.
- **`OfNat Real` exists only for `0` and `1`.** `(2 : Real)` does not elaborate. Write constants as
  `natCast N` (`NatCastArith`), **never** as `1+1+…`: `mach_mpoly`'s AC matching diverges on unary
  numerals — a degree-2 identity with constants near `1.4·10⁴` exhausted 4 000 000 heartbeats (20×
  the default) without progress. This is the operational form of "keep coefficients symbolic".
- **A literal `-0` (or `0 * t`) makes `mach_mpoly` GRIND, not fail.** Instantiating an existential
  constant at `0` produced `-(0 : Real) + -exp (exp x) = -0 - exp (exp x)`, and the normaliser did not
  finish inside a ten-minute build (2026-09-04). Any other witness — `1` — compiles in seconds. The
  tell is a build that *hangs*: `mach_mpoly` fails fast on goals it cannot close, so a long-running
  one is a normalisation blow-up. When `0` is genuinely needed, rewrite with `zero_mul`/`zero_add`
  (axioms) before any normaliser sees it.
- **`pgrep -f "lake build"` / `pkill -f pattern` MATCH THE SHELL RUNNING THEM** and have killed the
  session twice on one day (2026-09-04). Use `ps -eo pid,args | grep -F <pattern> | grep -v grep`.
- **`forbid_axioms` in `claims.json` is a SUBSTRING match, not a name match.** It is what lets one
  entry forbid a family (`"analytic_"`), but it also means `analytic_finite_zeros` forbids
  **`analytic_finite_zeros_compact`** — and the compact one is the only one that exists as a
  declaration. Copying the usual `sorryAx / zero_count_bound_classical / analytic_finite_zeros` trio
  onto a claim whose theorem legitimately rests on the compact axiom makes the gate **fail a true
  claim** (cost me a full audit cycle on 2026-08-29). For the reverse containment — a sound axiom
  whose name contains an unsound one, `rolle_ct` ⊃ `rolle` — use `forbid_axioms_exact`, which matches
  whole tokens. Audit a new entry alone first: `claim_audit.py --registry <two-entry file>` takes
  seconds where the full registry takes many minutes, and it lets you run the convict copy too.
- **A theorem whose conclusion is a ledger obligation needs a BINDER, not an arrow.**
  `tools/obligation_ledger_check.py` reads a conclusion as the tail after the last top-level `:`,
  having first stripped binders of the obligation's own type. So `foo : A → B` has tail `A → B` and
  is counted as a **discharger of `A`** — if `A` is a *refuted* row the gate reports a contradiction
  that does not exist, and if `A` is *open* it reports the row as stale. Write `foo (h : A) : B`,
  which strips correctly. (`depth3DecayExp_of_hard` is the worked case; both forms were run against
  the parser before choosing.)
- **A CONDITIONAL THEOREM IS NOT EVIDENCE UNTIL ITS HYPOTHESES ARE INSTANTIATED.** Two hypotheses in
  the `S > 0` pole layer were *unsatisfiable for every `q`*, so the flagship
  `positive_branch_impossible` was vacuously true and proved nothing — and **every gate passed**, for
  weeks. `False → P` is provable, cites no bad axioms, and discharges any obligation. Build a
  **specimen** (`GermClearedSpecimen`) discharging every hypothesis, and ship it with the capstone;
  it then fails to compile if a hypothesis ever becomes unsatisfiable again. Tell-tale before it was
  found: the capstone had **no caller and no specimen anywhere**.
- **Suspect `∀ n` hypotheses at indices nobody consumes.** `∀ r, DerivCoprime q r` was false at
  `r = 0` (`pnsum 0 _ = []`, and everything divides the zero polynomial) while every proof site used
  `r + 1`. If no site applies a hypothesis at index `k`, ask whether it *holds* at `k`.
- **`pderiv` is LENGTH-PRESERVING, so its output always carries a trailing zero** (`pderiv [a,b] =
  [b, 0]`) and is **never `PNormal`**. Any hypothesis asserting canonicity of a `pderiv`/`pnsum`
  image is unsatisfiable. Use `pnorm` first, or a normalisation-invariant lemma — `euclid_lemma'`
  drops `euclid_lemma`'s `PNormal` side condition entirely, since `Pdvd` already sees only `pnorm`.
- **`obtain` on a `GEvEq` entry against `expCoeffs` yields an UNREDUCED application** —
  `a x = (fun C x => bipev C x (exp (S x))) C x` — so `rw [← e]` will not match the beta-reduced
  goal. Bind it through a typed `have e' : a x = bipev C x (exp (S x)) := e x hx`.
- **`find … -not -path '*/Discovered/*'` UNQUOTED silently double-counts.** The shell expands
  `*/Discovered/*` against the working directory before `find` sees it, so `-not -path` excludes one
  matched file and every *other* match becomes an extra search root — the same files are then walked
  twice. **Measured once, 2026-08-28, under `bash` from `foundations/`**: quoted **7 393**, unquoted
  **8 888**. Deliberately *not* refreshed with the other counts, because the figure is fragile in
  exactly the way it documents — a script recomputing it broke twice, and the reason is worth more
  than the number: **the unquoted form gives 8 888 under `bash` and NOTHING under `sh`**, since the
  two shells differ on an unmatched glob. So it varies with the corpus, the working directory *and*
  the shell. It fails *upward* under bash and reads as a bigger corpus, which is why it survived into
  this file.
  Sanity check any corpus count against the all-files total; an "excluding X" figure that exceeds it
  is impossible.
- **A gate's own self-test can go stale when the corpus improves.** `obligation_ledger_check.py`'s
  canary 9 is a literal specimen, and its `open` row must name something no theorem can conclude —
  it named live obligations twice and both were discharged the same day, failing the gate because
  work succeeded. `discharged`, `refuted` and `reduced` specimens are stable; `open` is not.

- **A GRINDING TACTIC DOES NOT JUST BURN TIME — IT CAN TAKE THE MACHINE DOWN, and `maxHeartbeats`
  does not bound it.** On 2026-09-08 this box (121 GB RAM, 16 GB swap) went unresponsive and was
  power-cycled by hand. The journal settles the cause: in **13 days of uptime there were exactly
  two days with any memory pressure at all** — Sep 05 (598 events, ending with VSCode OOM-killed,
  which is the "vscode crashed" of that session) and Sep 08 (608 events, starting 14:35:04, power
  key pressed 27 minutes later). Both are days this corpus was worked on; no other day produced a
  single event. Nothing was OOM-killed on the 8th, because the kernel never got the chance — the
  desktop stopped responding first.
  **Measured, same day:** one `lake env lean` on ONE emitted Forge artifact peaks at **3.4 GB RSS**.
  Adding ONE `mach_linarith` arm to ONE theorem's closer alternation takes it to **7.8 GB**, and it
  still only reaches the heartbeat timeout rather than a conclusion — a wide `first | … |` pays for
  every arm that fails. The trap is the obvious next move: when a proof times out you RAISE
  `maxHeartbeats`, which buys the grinding tactic more time **to allocate**. The budget is denominated
  in heartbeats and **nothing is denominated in bytes**.
  This is the resource face of gotchas already in this file (`mach_mpoly` GRINDS rather than fails on
  a literal `-0`; the tell is a long run, not an error). What is new is that the blow-up escapes the
  build. **Run exploratory elaborations through `tools/capped_lean.sh`** — a transient scope with
  `MemoryMax` and no swap, so a runaway is killed by its own cgroup and the desktop survives. It
  reports a kill as a RESOURCE verdict in as many words, because a killed run read as a failed proof
  is this corpus's five-costume "instrument that can only return one value" all over again.
  Three canaries (`--selftest`): a hog is killed, a control survives, an ordinary exit status passes
  through. Default cap 16 G, per invocation — parallel harnesses multiply it.

- **`mach_decimal` PROVES `0.5 + 0.5 = 1.0` AND DOES NOT PROVE `0.5 + 0.5 = 1`.** The two differ
  only in how the right side is spelt: `1.0` is `realOfScientific 10 true 1`, `1` is the `OfNat`
  literal, and `Basic.lean` bridges them by a **theorem** (`realOfScientific_one_dot_zero`, an axiom until
  2026-10-04) rather than by computation. Nothing in the decimal simp set crosses that line, so the tactic stalls one
  rewrite short and leaves `1 = realOfScientific (5 + 5) true 1` open — which reads exactly like
  "the fact is false" rather than "the tactic stopped". Use **`mach_decimal_ofnat`**
  (`MachLib/Decimal.lean`), which retargets the goal through the bridge first. `OfNat Real` exists
  only for `0` and `1`, so `2`/`3` arrive as `1+1`/`1+1+1`; those bridges are covered too.
  **It also cannot subtract one decimal literal from another**: `0.7500 - 0.4375 = 0.3125` fails,
  while `1 - 0.25 = 0.750` (an `OfNat` minus a decimal) and every sum and product go through. The
  error names `realOfScientific_pos`, which reads like a sign problem, not a missing rule. Prove the
  addition it inverts and convert with `antiwindup_sub_eq_of_add_eq` (`AntiWindupPITracking`);
  `machdecimal-no-literal-subtraction` in `tools/absence_claims.json` fires if that ever changes.
  State positivity strictly (`0 < c`, then `le_of_lt`), the form its own tests exercise.
- **`first | mach_ring | X` IS WRONG WHENEVER `mach_ring` CAN PARTIALLY SUCCEED.** On
  `1*0.5 + 1*0.5*1 = 1` it normalises to `0.5 + 0.5 = 1` and stops. It does **not fail**, so
  `first` counts the arm as successful and never tries `X` — the goal is simply left open, and the
  error surfaces later as "unsolved goals" pointing at the wrong place. Sequence instead:
  `(try mach_ring) <;> mach_decimal_ofnat`. This is the sharper form of the `first`-does-not-
  backtrack entry above: the hazard is not only an arm that ERRORS, it is an arm that makes
  PROGRESS without closing. Cost an hour on 2026-09-08; found only because the isolated tactic
  worked and the alternation did not.
- **`affine_lower` / `affine_upper` (`MachLib/Linarith.lean`) are what let a Forge caller USE its
  callee's proved range.** `A ≤ a + b·x ≤ B` from `b ≥ 0` and `lo ≤ x ≤ hi`, with the endpoint
  values arriving as *hypotheses* (`A = a + b·lo`) rather than being computed. That is deliberate:
  a kernel's declared bound is written in its own constants (`AUDIO_CENTER_HZ * (1 - AUDIO_SPAN)`,
  not `220.0`), so left as an equation it is a pure ring identity with every constant an opaque
  atom, and decimal arithmetic is needed only when the bound is a bare numeral. Forcing the
  literals early would push decimal arithmetic into every step. Forge emits these for callers that
  compose; see forge's CLAUDE.md for the emission side.

- **A LEMMA STATED IN `OfNat` FORM CANNOT UNIFY WITH A DECIMAL GOAL, AND NOTHING REPORTS IT.**
  `OfNat Real` exists only for `0` and `1`, so this corpus states band lemmas over
  `(1+1+1) - (1+1)*s`. Forge emits `3.0 - 2.0*t`, which elaborates to
  `OfScientific.ofScientific 30 true 1`. Same number, different term, no unification, no
  diagnostic — the lemma simply never fires, and the goal it can no longer reach gets written up
  as needing new mathematics.
  **It cost a theorem for months.** `smoothstep_le_one` has been here for years, built on the
  certificate `1 - s²(3-2s) = (1-s)²(1+2s)` (`one_sub_smoothstep_factored`), while Forge's
  CLAUDE.md recorded that same bound as wanting "a real polynomial-positivity route". Nothing was
  missing. `smoothstep_nonneg`'s docstring *still* claims it "matches the form Forge emits" — it
  did, until the emitter changed under it. **A stale docstring asserting compatibility is worse
  than none: it is the thing you check before concluding the lemma is unusable.**
  Use **`mach_ofnat_numerals`** (`MachLib/Decimal.lean`) to bridge the spelling. It covers `2.0`
  and `3.0` only, because `OfNat` reaches no further and those are the band-lemma coefficients.
  Generalisation of the rule already in this file under `iterate_affine_bound`: **check whether
  the lemma EXISTS and cannot UNIFY before pricing new mathematics.** On 2026-09-08 that rule
  would have saved three separate wrong diagnoses in one session.

- **`BoundedGermTranscendence` / route `(fm)`: every NAMED step is a theorem, and the route is NOT
  closed.** (The OBLIGATION is discharged since 2026-11-24 by another route -- see "`BoundedGermTranscendence`
  discharged (2026-11-24)". Route `(fm)` stays open and is no longer needed for the row.) Read `MachLib/LogGermAssembly.lean`'s docstrings for the detail — they sit next to the
  code and cannot drift from it; this entry is a pointer, not a copy. The chain is
  `not_ratGerm_log_comp_of_pole` → `substituted_coeff_splits` → `crossDiff_log_part_evZero`
  ← `minimal_crossDiff_evZero`, with the algebra in `MachLib/RatGermAlgebra.lean`.
  Four things a reader needs *before* opening the module, because each one has already cost a
  session:
  * **Cite `not_ratGerm_log_comp_of_pole`, not `not_ratGerm_log_of_pole`** — the route carries an
    abstract `S`, the pole version concludes about `log (pev P x / pev Q x)` verbatim.
  * **`witness_audit` is structurally blind here.** These theorems conclude `False`, so they land in
    its "refutation theorem(s) NOT APPLICABLE" bucket and a green line says nothing about them.
    `no_rational_log_germ_specimen` is the vacuity check, done by hand.
  * **The descent must run on the SUBSTITUTED list, not `gdrel`** — `gdrel`'s coefficients carry
    `exp` and `top_two_multiplier_splits` proves that shape is not separable.
  * **Chained is not composed.** No theorem runs the chain end to end at the obligation's own data,
    and the obligation needs more besides. **The ledger is unmoved: 4 distinct open obligations.**

- **READ THE MODULE NAMED AFTER THE ROUTE BEFORE ADDING TO IT.** `LogRatDeriv` already carried
  `logRat_deriv_eq` (leg 1 fully composed), `cross_of_div_eq_div` and `logRat_cross_identity` (the
  derivative identity cleared in one step). A first pass at `LogDerivCleared`/`LogGermAssembly`
  re-proved the last two and re-derived the first inline — and `LogRatDeriv`'s own header warns
  about exactly that failure, quoting `(fk)`: *"bricks re-deriving generic machinery because the
  summit was never checked"*. Deduplicated 2026-09-09; the theorem count went **down** (7 681 →
  7 679), which is the signature to expect.
  The search that would have caught it took one command — `grep -rn "RatGerm (log" MachLib/` — and
  I ran it only after building. **Grep the route's own name, not just the lemma you want.**
  Note also that `LogRatDeriv`'s header lists more as remaining than actually did: it names the
  cross-multiplication as open while `logRat_cross_identity`, in that same file, performs it. What
  genuinely remained of leg 2 was the `peq_of_ev_eq` promotion.

- **A CORRECT THEOREM YOU CANNOT REACH BECAUSE THE TERM DOES NOT MATCH — one failure mode, four
  costumes, and it cost this corpus four separate wrong diagnoses on 2026-09-08/09.**

  | mismatch | what it cost |
  |---|---|
  | `3.0` vs `1+1+1` | `smoothstep_le_one` existed and was written up as needing new mathematics |
  | `OfNat` vs `OfScientific` | `mach_decimal` stalls one rewrite short of `= 1` |
  | `0 - _` vs `-(_)` | `neg_div` silently does not fire; a backward `rw` against `= 0` finds the zero INSIDE `0 - _` — one instance was a 200 000-heartbeat timeout |
  | a literal quotient vs an abstract germ | `not_ratGerm_log_of_pole` was not citable by the route that needed it |

  Different mechanisms, one shape: the VALUES are equal and the TERMS are not, `rw` and `apply`
  match syntactically, and nothing reports it — a lemma that stops applying looks exactly like a
  lemma that was never strong enough.
  **The check: when a lemma "should" apply and does not, compare the TERMS before concluding
  anything about the mathematics.** Bridges that exist: `mach_ofnat_numerals` (numerals),
  `realOfScientific_*_dot_zero` (decimal↦`OfNat`), `ratGerm_congr` (germ equality on a ray).
  Two of the four are now compile PROBES in `tools/absence_claims.json`
  (`machdecimal-ofnat-boundary`, `negdiv-vs-zero-sub`) rather than prose, so they fire if the
  mismatch is ever closed — notes decay, instruments do not, and this file has three stale route
  headers from 2026-09 to prove it.

- **PUT A LEMMA WHERE ITS NAME WOULD BE LOOKED FOR, NOT WHERE IT WAS PROVED.** `MachLib/
  RatGermAlgebra.lean` (2026-09-10) holds `RatGerm`'s closure under `+ − × ·⁻¹`, germ congruence,
  and the coefficientwise versions for `gadd`/`gscale`/`gyd`. All of it was written while proving
  `¬ RatGerm (log ∘ S)` and all of it sat in `LogGermAssembly`, where nobody asking *"is `RatGerm`
  closed under products"* would look.
  **The cost of getting this wrong is measured, not hypothetical.** One day earlier this same arc
  re-proved `cross_of_div_eq_div` and `logRat_cross_identity` because they lived in `LogRatDeriv` —
  a module named after the ROUTE rather than the lemmas — and the search that would have found them
  was never run. Leaving `ratGerm_add` in a log-specific file sets the identical trap.
  A pure move shows a distinctive gate signature worth recognising: **module and file counts move,
  theorem counts do NOT**. If a "refactor" changes the theorem count, it is not a refactor.

- **THIS FILE IS A POINTER, NOT A COPY — and one session grew it 39%.** On 2026-09-08/10 the
  route-A work added **105 lines** here restating what `LogGermAssembly`'s docstrings already said,
  and said less well: the module carried five mentions of `top_two_multiplier_splits` to this file's
  two. Condensed to 17. Detail belongs beside the code, where it cannot drift from what it
  describes; this file carries what a reader needs *before* deciding which module to open.
  The same discipline as the counts policy one section down — **prose is a copy and never
  authoritative** — applied to prose about CODE rather than prose about NUMBERS. The failure mode is
  identical and this corpus has three stale route headers from 2026-09 to show for it.
  **Before adding a long entry here, ask whether it belongs in the module docstring instead.**
  555 lines at that session's start, 772 at its peak, 684 after the trim.

## Counts: the gate is the source, prose is a copy

**No count in prose — a claim total, an axiom total, an open-obligation total, a job count — may be
written from memory or arithmetic-in-the-head. Run the gate, read its number, paste it.** Prose is a
copy of gate output and never authoritative.

This is policy, not advice, and it is empirical: in the 2026-08 arc three separate remembered counts
went into a changelog wrong (`claims 429` for 431, `claims 439` for 438, and an earlier `5 851
theorems` by an unrecorded method that nobody can reproduce). The gates were right every time and
cost about a second each. A wrong count is worse than a missing one, because it reads as measured.

Corollary for the gates themselves: **a check that is silent on success is indistinguishable from a
check that did not run.** Print the figure even when nothing is wrong — `check_obligations.sh` prints
its footprint tally for exactly this reason.

**Since 2026-09-05 this policy is enforced, not just stated.** `tools/prose_counts_check.py` reads
`tools/prose_counts.json`, a registry of every tracked figure in `README.md`, this file and
`what_is_proven.md` — each a regex over the prose plus the command or artifact that measures it —
and fails the run on drift (`DRIFT`, exit 1) or on a source it cannot evaluate (`UNAVAILABLE`, exit
2, never a pass). It is wired into `check_all.sh` with a three-canary selftest. **The discipline it
imposes: when you put a number in one of those documents, register it in the same change**, or it
is exactly as unchecked as before. The trigger was this very section: the file that carried the
policy had sixteen files and eighty theorems of drift in its own architecture paragraph, and
`what_is_proven.md` said "260 axioms" for ten weeks after the ledger said 243.

## Status

Lean `v4.32.2`, branch `poly-euclid-spine` (`master` is fast-forwarded to it on push since
2026-09-05; the CI workflows and the site's links read `master`). Run everything with
**`foundations/tools/check_all.sh`** (every gate and harness, `rc = 0` iff all green; `--selftest`
proves it conducts a failure to its own exit code; the run prints its own gate count). Do **not** assemble a `{ gate1; gate2; … }` block by hand — such a block exits with its
*last* command's status, which reported `exit 0` over a failing claim audit on 2026-08-30. Same
disease as `gate | tail` reading `tail`'s status, one level up. The aggregator prints its own coverage on every
run (**842 of 1 107 modules reachable, 12 documented unreachable** as of 2026-11-16); quote it from
the run, not from here. `sorryAx`: 1, allowlisted.
**202 axioms pinned** — 243 across the whole 2026-08 EML arc, including the `S > 0` repair and
the entire depth/decay programme below, then thirteen added on 2026-09-14 (`real_fpfinite`, `real_round_finite`,
`u_lt_one`; then `float_lit_1_5`, `float_lit_0_4`, `float_lit_0_05`, `real_exp_finite`, `real_sinh_finite`,
`real_cosh_finite`, `real_log_finite`, `u_le_half`, `u_le_inv_two_pow_52`, `real_abs_eps_eq_zero`), then five proved on
2026-10-26 (`exp_tangent_line_strict`, `exp_gt_two_x`, `tanh_zero`, `sqrt_one`, `u_le_one`) and two on 2026-10-27
(`HasDerivAt2_sub`, `hasDerivAt_implicit`), then two FALSE ones removed the same day (`interval_scale_unit_lit_le`,
`interval_weight_sum_le`), then six proved on 2026-11-24 (`sqrt_zero`, `sqrt_neg_zero`,
`exp_exp_minus_exp_strictly_increasing`, `exp_one_lt_three`, `u_lt_one`, `u_le_half`). Obligations ledger: **25 rows, 6 open rows, 3 distinct open
obligations** (a reduction cycle and a proved equivalence each carry several rows for one debt).

**The depth-4 rung's `const_left` cell is proved from it** (`depth_four_decay_const_left_tower3`,
`MachLib/EMLDepth4ConstLeft.lean`, 2026-09-05): one of the four cells of `NodeDecayBound 3 3`, at
depth-3 children and tower height 3. The other three cells are not, and `EMLDecayLadderStep`'s
route map prices them at ~2 400 lines; `EmlGermApproachResearch.md` says the next move on the
ladder is the falsification search, not another cell. The ledger did not move — a cell is not a
rung.

**The `fxpid` join was SIZED on 2026-09-05 and BUILT on 2026-09-05/07** — four obstacles,
four modules, all reachable and `sorryAx`-free. Read `what_is_proven.md` §2 before touching any of
it, and do **not** re-derive these: `SignedFixedPoint` (signed Q16.16 as a pair-of-unsigned
difference, so negation is a swap and subtraction is exact), `TwoStateTracking` (the contracting
measure — a maximum of *linear functionals*), `SignedPILoop` (`spiloop_tracks_exact`, the join with
an integrator), `QuadTracking` + `spiloop_tracks_exact_complex` (the under-damped case in a squared
measure), `ThreeStateTracking` (the derivative term).

Four findings from that arc that will save a session:

* **`iterate_affine_bound` was ALWAYS generic** over any `s(k+1) ≤ L·s k + ε`. The thing recorded as
  a "missing non-scalar trajectory lemma" was a missing *measure*, not a missing lemma. Check
  whether the general form already exists before pricing a generalisation.
* **A componentwise measure cannot work, and this is proved, not observed** —
  `weighted_max_cannot_contract_integrator`. A weighted maximum of components never contracts a
  loop containing an integrator, for *any* gains, because moduli discard the sign that makes the
  feedback negative. `ρ(M) < 1` while `ρ(|M|) ≈ 1.03–1.14`. Do not try it again.
* **The eigenstructure is FORCED by the structural rows, so the contraction hypotheses are ring
  identities** — for the 2×2 real case, the 2×2 complex case *and* the 3×3. The caller supplies only
  the eigenvalues of its own quantised gains and a bound on their moduli; there is no side
  condition and no decimal arithmetic anywhere in these files.
* **`sfxmul` IS NOT THE MULTIPLY FORGE EMITS, and the gap is 1 ulp.** Forge's Verilog does
  `(A*x) >>> FRAC`; an arithmetic shift is FLOOR, toward `−∞`. `sfxmul` is a difference of
  truncated unsigned products, so it truncates toward ZERO. They agree on non-negative products
  and differ by one `ulp` otherwise — found by simulating the emitted RTL under Verilator for 40
  steps (floor matched every step, `sfxmul` diverged at step 3). Forge's own certifier uses floor.
  Both are inside the `2·ulp` envelope the proof consumes, so use `spidloopOf_tracks_exact`
  (`SignedLoopEnvelope`), which takes the envelope as a hypothesis, rather than assuming the model
  is the hardware. For the shift specifically use `spidloopOf_tracks_exact_floor`: its hypothesis
  is just "each product is `≤ 1 ulp` BELOW exact, never above", which is what `>>>` does, and it
  gives `K·3·ulp` per step — HALF what `sfxmul` gives, since one-sided-at-one beats
  two-sided-at-two.
* **A deadbeat specimen is VACUOUS for the PID measure.** `m3` is a norm only when the
  eigenvalues are distinct and none is `0` or `1`; at `λ = 0` every functional vanishes and the
  bound reads `0 ≤ 0`. `SignedPILoop` uses a deadbeat specimen as its evidence and that is correct
  *there*. Reusing the instinct one dimension up produces a bound that cannot fail, with every gate
  green. `SignedPIDLoop` ships its specimen at `λ = 1/2, −1/2, 1/4` for exactly this reason.
* **I predicted the 3×3 would NOT come free and was wrong.** A PID loop has *two* structural rows
  (integrator and delay `xₚ' = x`), not one. `ThreeStateTracking`'s header records the correction.
  The check was one sympy command; the estimate was made from the shape of the problem rather than
  from the algebra. When the next such estimate appears, run the command.

Do not write a positive-feedback "join" inside the unsigned model; it would be true and hollow.
And `pid_trajectory_from_bits` is **still** not the end-to-end result — it quantifies its per-step
error universally. The three-row `spidloop` datapath is **built** (`SignedPIDLoop`,
`spidloop_tracks_exact`, 2026-09-07): integrator exact, delay row a *wire*, all error in the state
row's three multiplies, scaled by the measure's leading coefficients. The complex-pair case is **also done**
(`ThreeStateQuadTracking`, 2026-09-07): the measure splits as `f² + (g₁² + g₂²)`, a step multiplies
the parts by exactly `r²` and `σ²+ω²`, and all nine relations are ring identities in `r, σ, ω`. So
every PID design is covered whatever its damping. It is joined to `spidloop` as well
(`spidloop_tracks_exact_complex`), so **both** PID theorems are joins about the same loop and the
whole PI/PID arc is closed: real and complex, 2x2 and 3x3, measure and datapath.

**`Depth3ApproachBelow` is DISCHARGED** (`depth3ApproachBelow_holds`, `MachLib/EMLDepth2Form.lean`,
2026-09-05) — the decaying-floor replacement for the refuted `depth_le_three_gap_below`: a depth-≤3
tree that dips below `k` on a ray does so by at least `exp (−C − exp (exp x))`. Footprint is the
plain algebra/`exp` spine (`one_add_le_exp`, `exp_gt_one_plus_self`, `mul_pos`, …), no analytic
axiom, `sorryAx` 0. The last branch — `A = eml a₁ a₂` bounded — was sized as needing a
rate-separation lemma the corpus lacked; it does (`d3b_sep`), and it is one lemma: both excesses
are `Θ(1/x)`, and a first-order tie is decided *against* the hypothesis by `log (1 + y) ≤ y` versus
`exp v − 1 ≥ v`. Ledger row added (`Depth3ApproachBelow`, discharged); `Depth3ApproachBelowEml`
removed from `tools/hypothesis_baseline.json` because it now has a producer. Read the module's
route-map section before extending the depth ladder: it records what the estimate got right and
wrong.

**The `S > 0` branch was VACUOUS and is now repaired** (`a10b3b5b`, 2026-08-24). Two pole hypotheses
were unsatisfiable for every `q`: `∀ r, DerivCoprime q r` (false at `r = 0`) and
`∀ r, PNormal (pnsum r (pderiv q))` (false at every `r ≥ 1`). The first was weakened to `r + 1`
(proof-neutral); the second was **deleted** — it fed one `euclid_lemma` call and was not merely
unsatisfiable but decorative. `GermClearedSpecimen` now discharges every hypothesis at `q = x`,
`P = 1`, `Q = x`, giving

```
no_proper_cleared_relation_inv_x : ClearsToExp (1/x) fs → GProperRel (log(1/x)) fs → False
```

with **no pole hypotheses assumed**. `pIrred_X` is the corpus's first `PIrred` construction. Read the
changelog's `(ci)` VOID before citing anything about this branch.

**Degree-`d` is closed.** `ClearsToExp` (a class whose members clear, over one common
eventually-non-vanishing denominator, to `expCoeffs` images) discharges all three obligations of
`minimal_expRel_identity_in`; `no_proper_cleared_relation` takes no `hmin`, no `Cs`, no split and no
degree bound. Two findings worth carrying: `gscaleSub` denominators do **not** multiply (the step is
asymmetric — only one factor per product is ever dirty), so no denominator *bound* is needed; and
`EvNonvanish` (non-zero on a tail) is required over "not eventually zero", because germs have zero
divisors and the weak form silently breaks properness.

**Still open.** Read the ledger, not this paragraph — a gate checks the ledger and nothing checks
prose, so if they disagree the ledger is right. Three obligations closed in the 2026-08 arc, taking
the count six → four: `SignHardCase` (`signHardCase_holds`, `d7b8d28c`),
`NegativeTranslationGrowingLeft` (`negativeTranslationGrowingLeft_holds`, 2026-08-28,
`EMLNegTranslation`), and `OneQueryDichotomy` (`oneQueryDichotomy_holds`, 2026-08-29,
`EMLCtxDivClamp` — via `divClamp`, supplying the two `div` side conditions the obligation omits).
`BoundedGermTranscendence` closed on 2026-11-24 (`boundedGermTranscendence_holds`), taking it four → three.
The **three** distinct open obligations are: the `DecayFloor` ⇄ `EmlGermApproach` ⇄ `GrowthEnvelope`
cycle (**one** obligation, three rows), `TowerLowerBound` ⇄ `TowerReducesToSign` (one obligation, two
rows, equivalent since `SignHardCase` fell), and `OneQueryLevelSet` —
which does **not** follow from `OneQueryDichotomy`; it reduces to `q_F(sign) ≥ 2`, and
`EMLOneQueryGlobal` exists to keep the two apart. Its residue as first stated was **false** (see
"The one-query residue was false (2026-11-16)"); the open obligation is the repaired `OneQueryLevelSetResidue'`.

Recent arc: **EML characterised** as exactly the `exp`/`log` closure of `ℝ`; then
`s(1/x) ∈ {7,9,11}` proved, `d(1/x)` frozen at `{3,4}`, and a depth- and size-indexed **growth
envelope** built. Start here:
`monogate-research/exploration/inv_x_termination_route_2026_08_06/EML_STATUS.md`, and
`FRONTIER_BRIEF_3.md` for the open questions.

**2026-08-26/27 — the decay programme, `(dk)`–`(dy)`.** Four things a new session should know before
touching it, because each was learned the expensive way:

1. **The induction search is closed, on both sides.** `EMLLadderMeasure`: no `Nat`-valued measure on
   trees that descends to both children can carry it — syntactic (`recipTree` costs two steps while a
   step buys one) or germ-based (`EMLGermApproach` §4: growth does not descend to the *right* child,
   unboundedly). **Widened 2026-09-22** (`EMLPolarityMeasure`): the same obstruction holds for a
   measure into **any well-founded order** descending to both children — lexicographic, vector,
   ordinal rank — proved from well-foundedness alone, so the `Nat` step arithmetic was incidental.
   Stated at that width and no wider: a mutual induction over `(tree, polarity)` with *different*
   relations per polarity, a measure descending on one side only, a well-founded relation on germs,
   and non-structural arguments are untouched.
   **Widened again 2026-09-23** (`EMLPeelRecursion`): the one-sided *syntactic* route — the peel,
   measured by the leftmost-spine length — genuinely descends and terminates in `≤ j` steps, and
   dies on its **base case** instead: `PeelTerminalNoCancel ↔ GrowthEnvelope` and
   `PeelTerminalConstZero ↔ EmlGermApproach`, so both cells a peeling recursion can stop at *are*
   the obligation. **Price the terminal cell, not only the measure.**
   **And once more the same day** (`EMLProductMerge`, mechanism 7): the peel's unpaid price — the
   merged germ `A₂·C`, *"for which EML has no node"* — is payable, because `EMLRingClosure` makes
   EML closed under `×` with **no hypotheses** (`mulGen_eval`) and `EMLCharacterisation` says the
   class **is** the `exp`/`log` closure of ℝ. A merge costs **115 depth levels**, one per peel, so a
   depth-`j` pair's accumulator is an EML tree of depth `≤ 116·j` — bounded, and therefore back
   inside (6): `peelTerminalAccum_iff_emlGermApproach`, **with a converse**. Stated at width:
   **no enlargement of the germ class can shrink a terminal cell**
   (`terminalCell_of_class_is_the_conjecture`); dropping the syntax loses the measure instead
   (`no_germInvariant_peel_bound`). **Price the CLASS before the cell** — *"no product node"* is not
   *"not closed under products"*, and the closure had sat in the corpus uncited by this programme
   since 2026-09.
   **And the pair route, same day** (`EMLPairDescent`, mechanism 8): a well-founded relation on
   **pairs** `(A, C)` — the class the research file put at the head of what was untouched, because
   every earlier mechanism measures one tree. It is well-founded (`peelRel_wf`), the peel decreases
   it, the run terminates in exactly `lspTree A` steps — and **its minimal elements are (6)'s T2
   cell**: `pairMinimal_iff : PairMinimal (A, C) ↔ A.lspTree = 0`, so
   `PairTerminalCell ↔ EmlGermApproach` with a converse and no depth inflation. Mechanism (4) does
   **not** transport (the cheap reciprocal is realised here and nothing follows, because the peel
   never asks for right-child descent), and the cell cannot be shrunk:
   `base_must_contain_constZero`. The sharpest fixture reading in the programme comes out of it —
   `decayFloor_of_emlGermApproach` routes **every** instance of the obligation through
   `(const 0, approachTarget t)`, so the pair measure is **zero on the whole obligation**
   (`decayFloor_reduction_is_minimal`). **Compute a relation's MINIMAL ELEMENTS before its
   measure**; and if a candidate parameter is constant at `const 0`, it is constant on everything
   the conjecture reduces to.
2. **The missing input is named and placed.** `EmlGermApproach` (`EMLGermApproach`) is the obligation
   at its narrowest, equivalent to `DecayFloor`. Its *per-pair* form is a corollary of Hardy (1912);
   **the entire open content is the position of one `∃ k`**. **No axiom has been spent on it,
   deliberately.** It is now a **separate research programme with its own file — read
   `EmlGermApproachResearch.md` before writing any Lean against it.** That file carries the exact
   conjecture, the adversarial families already built, the eight failed descent mechanisms, the
   surgical question for a specialist, and **exit criteria for PROVED / REFUTED / ASSUMED decided in
   advance.** Engineering effort on the other five open obligations should not wait on it.
3. **The ladder reaches the obligation.** `decayFloor_of_ladderInputs` (`EMLValueGap`): `DecayFloor`
   follows from per-depth `NodeDecayBound` + `LowerEnvBound`, footprint-clean. `decayFloorUpTo_three`
   is proved (the top was depth 2 for the whole arc); depth 4 needs `NodeDecayBound 3`, whose only
   known route is the depth-≤2 cell enumeration that `FRONTIER_BRIEF_3` §4 Q2 measured and
   **rejected**. Do not start it without deciding that a bounded rung is worth it — bounded rungs do
   not move the ledger.
4. **Depth was never the parameter — height is, and `EMLHeightVsDepth` proves the gap.** Syntactic
   exponential height `ehTree (eml A B) = Nat.max (ehTree A + 1) (ehTree B)` bounds every
   `HeightModel` (`eh_le_ehTree`), so the existing `eh_le_depth` **factors through it**, and the
   factorisation is strict: a right spine of depth 3 has height 1. The payoff is not cosmetic —
   `decayFloorByHeight_of_heightModel` gets a **strictly larger** conclusion from the *same*
   `LeadingMonomialFloor` input, covering right spines of any length at level 1 where the
   depth-indexed form needs level 3. The old reduction was lossy and nobody had noticed.
   Two further facts, both machine-checked: height satisfies `left_le` and **fails `right_le` with a
   gap of exactly zero** (`no_ladderMeasure_with_ehTree`) — the *same side* the germ route fails on,
   by a completely different argument; and `ehTree` itself **overcounts**
   (`ehTree_overcounts_witness`: `eml (eml (const 0) var) var` has height 2 but evaluates to
   `e/x - log x`), so the chain `eh ≤ ehTree ≤ depth` has slack at both steps. **None of it moves the
   ledger** — still 6 distinct open obligations — and none of it touches `LeadingMonomialFloor`,
   which is where `decayFloor_of_heightModel` is actually stuck. The prompt to look here came from a
   complex-analytic measurement that does *not* transport; see the module docstring.

5. **Everything above is pointwise on purpose.** The hypotheses of `NodeDecayBound` and
   `ValueGapBound` are guarded *inside* the `∀ x`. An eventual reading would need `evSign_all` and
   with it the analytic block, across the entire ladder. It also blocks two converses — see `(dx)`,
   `(dy)` — and that is the accepted price.
