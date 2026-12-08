import MachLib.CertCheck.Core
import MachLib.CertCheck.Cover
import MachLib.DivisionError
import MachLib.FPModel
import MachLib.Sign

/-!
# Module-free certificates of Forge's corpus, re-decided by the kernel (Forge's LEAN_CHECKER_CORPUS_PLAN, phase A)

Forge certifies most of its fixed-point kernels with no arithmetic module at all: their computations are inputs,
constants, add, subtract, negate and multiply (Forge's RULINGS LC7, phase A: 86 Verilog kernels). This file is the
checker for their certificates, beside `CertCheck.Core`'s for thermal_settle (which it leaves as it is): the same
numbers (integers at scale `2^-1088`), the same enclosure-and-claim facts (`Enc`, `Holds`), Core's `var`, `neg` and
`mul` steps and their soundness, and four rules more.

**The model** (Forge's `docs/FIXED_POINT_SEMANTICS.md`, at any `Qn.16`): input words; a constant held as its word `k`;
add and subtract exact; negation exact; a multiply floored by `/ 65536`; a square `a * a` the same multiply, kept as
its own node because its enclosure is not the product of two independent intervals (`[0, M^2]` across zero). The
format is a parameter, its words `[wlo, whi]`; every node's COMPUTED range (enclosure widened by its claim) must lie in
it, so no word wraps.

**The exact value** is over MachLib's reals at the input words' values, a constant being the rational `n / d` its
source's decimal denotes (Forge's 2026-10-06 ruling) -- the theorem is about that function.

**What is checked** (Forge's RULINGS LC2 K3, LC7 K3): each node's claim against the requirement its rule computes from
its children's enclosures and claims, exactly: `add`, `sub` the children's claims summed; `const` the distance from
its word to `n / d`, compared as integers (`|k·Wd·d - n·P| ≤ c·d`); `mul` and `sq` Forge's product rule.

**No axiom is added; no `native_decide`.**
-/

namespace MachLib
namespace Real
namespace CertCheck

open FxSym (pow16 ulpp)

/-! ## The computation -/

/-- A module-free certificate's computation as a tree, each node carrying its claimed error (scale `2^-1088`). A
constant is its word `k` and its true value `n / d`. -/
inductive KTree where
  | var (i : Nat) (c : Int)
  | const (k n d : Int) (c : Int)
  | add (a b : KTree) (c : Int)
  | sub (a b : KTree) (c : Int)
  | neg (a : KTree) (c : Int)
  | mul (a b : KTree) (c : Int)
  | sq (a : KTree) (c : Int)
  deriving DecidableEq, Repr

/-- Forge's fixed-point model: the word at the root, given the input words `x`. -/
def kword (x : Nat → Int) : KTree → Int
  | .var i _ => x i
  | .const k _ _ _ => k
  | .add a b _ => kword x a + kword x b
  | .sub a b _ => kword x a - kword x b
  | .neg a _ => -kword x a
  | .mul a b _ => kword x a * kword x b / 65536
  | .sq a _ => kword x a * kword x a / 65536

/-- The exact value over the reals, at the input words' values, each constant its true value. -/
noncomputable def kexact (x : Nat → Int) : KTree → Real
  | .var i _ => mant (x i)
  | .const _ n d _ => ic n / ic d
  | .add a b _ => kexact x a + kexact x b
  | .sub a b _ => kexact x a - kexact x b
  | .neg a _ => -kexact x a
  | .mul a b _ => kexact x a * kexact x b
  | .sq a _ => kexact x a * kexact x a

/-- The computation without its claims: what a theorem states. -/
def shape : KTree → KTree
  | .var i _ => .var i 0
  | .const k n d _ => .const k n d 0
  | .add a b _ => .add (shape a) (shape b) 0
  | .sub a b _ => .sub (shape a) (shape b) 0
  | .neg a _ => .neg (shape a) 0
  | .mul a b _ => .mul (shape a) (shape b) 0
  | .sq a _ => .sq (shape a) 0

theorem kword_shape (x : Nat → Int) : ∀ t : KTree, kword x (shape t) = kword x t
  | .var _ _ => rfl
  | .const _ _ _ _ => rfl
  | .add a b _ => by simp only [shape, kword, kword_shape x a, kword_shape x b]
  | .sub a b _ => by simp only [shape, kword, kword_shape x a, kword_shape x b]
  | .neg a _ => by simp only [shape, kword, kword_shape x a]
  | .mul a b _ => by simp only [shape, kword, kword_shape x a, kword_shape x b]
  | .sq a _ => by simp only [shape, kword, kword_shape x a]

theorem kexact_shape (x : Nat → Int) : ∀ t : KTree, kexact x (shape t) = kexact x t
  | .var _ _ => rfl
  | .const _ _ _ _ => rfl
  | .add a b _ => by simp only [shape, kexact, kexact_shape x a, kexact_shape x b]
  | .sub a b _ => by simp only [shape, kexact, kexact_shape x a, kexact_shape x b]
  | .neg a _ => by simp only [shape, kexact, kexact_shape x a]
  | .mul a b _ => by simp only [shape, kexact, kexact_shape x a, kexact_shape x b]
  | .sq a _ => by simp only [shape, kexact, kexact_shape x a]

/-- The tree with the claim of its `j`th node, counting in preorder from `n`, replaced by `c'`; and the next count.
The controls' tool (a claim moved below its requirement must be refused); nothing is proved about it. -/
def setClaim (j : Nat) (c' : Int) : KTree → Nat → KTree × Nat
  | .var i c, n => (.var i (if n = j then c' else c), n + 1)
  | .const k m d c, n => (.const k m d (if n = j then c' else c), n + 1)
  | .add a b c, n =>
      let ra := setClaim j c' a (n + 1)
      let rb := setClaim j c' b ra.2
      (.add ra.1 rb.1 (if n = j then c' else c), rb.2)
  | .sub a b c, n =>
      let ra := setClaim j c' a (n + 1)
      let rb := setClaim j c' b ra.2
      (.sub ra.1 rb.1 (if n = j then c' else c), rb.2)
  | .neg a c, n =>
      let ra := setClaim j c' a (n + 1)
      (.neg ra.1 (if n = j then c' else c), ra.2)
  | .mul a b c, n =>
      let ra := setClaim j c' a (n + 1)
      let rb := setClaim j c' b ra.2
      (.mul ra.1 rb.1 (if n = j then c' else c), rb.2)
  | .sq a c, n =>
      let ra := setClaim j c' a (n + 1)
      (.sq ra.1 (if n = j then c' else c), ra.2)

/-! ## The four new rules -/

/-- `const`: the word `k` within `c` of `n / d`, compared exactly as integers; the enclosure `n / d` rounded outward. -/
def constStep (k n d c : Int) : Option Enc :=
  if 0 < d ∧ iabs (k * Wd * d - n * P) ≤ c * d then some ⟨(n * P) / d, cdivBy (n * P) d, c⟩ else none

/-- `add`: exact; the claim covers the operands' claims. -/
def addStep (A B : Enc) (c : Int) : Option Enc :=
  if A.e + B.e ≤ c then some ⟨A.lo + B.lo, A.hi + B.hi, c⟩ else none

/-- `sub`: exact; the claim covers the operands' claims. -/
def subStep (A B : Enc) (c : Int) : Option Enc :=
  if A.e + B.e ≤ c then some ⟨A.lo - B.hi, A.hi - B.lo, c⟩ else none

/-- A square's low end: the smaller end's square away from zero, `0` across it (rounded down). -/
def sqrLo (A : Enc) : Int :=
  if 0 ≤ A.lo then fdiv (A.lo * A.lo) else if A.hi ≤ 0 then fdiv (A.hi * A.hi) else 0

/-- `sq`: Forge's product rule with both operands the same node; the enclosure `[sqrLo, M^2]`, `M` the larger
magnitude, rounded outward. -/
def sqStep (A : Enc) (c : Int) : Option Enc :=
  if mulReq A A ≤ c * P then some ⟨sqrLo A, cdiv (supAbs A.lo A.hi * supAbs A.lo A.hi), c⟩ else none

/-! ## The checker -/

/-- One piece: its box of input words, its format's words `[wlo, whi]`, its computation. -/
structure KPiece where
  box : List (Int × Int)
  wlo : Int
  whi : Int
  tree : KTree

/-- A piece with its `j`th node's claim (preorder from the root, `0`) replaced by `c'`. -/
def withClaim (p : KPiece) (j : Nat) (c' : Int) : KPiece := { p with tree := (setClaim j c' p.tree 0).1 }

/-- Every word within `e` of `[lo, hi]` is a word of `[wlo, whi]`. -/
def inRange (wlo whi : Int) (N : Enc) : Bool :=
  decide (wlo * Wd ≤ N.lo - N.e) && decide (N.hi + N.e ≤ whi * Wd)

def guardR (wlo whi : Int) : Option Enc → Option Enc
  | some N => if inRange wlo whi N = true then some N else none
  | none => none

/-- The checker. `none` proves nothing. -/
def kchk (p : KPiece) : KTree → Option Enc
  | .var i c =>
      match boxGet p.box i with
      | some b => guardR p.wlo p.whi (varStep b c)
      | none => none
  | .const k n d c => guardR p.wlo p.whi (constStep k n d c)
  | .add a b c =>
      match kchk p a, kchk p b with
      | some A, some B => guardR p.wlo p.whi (addStep A B c)
      | _, _ => none
  | .sub a b c =>
      match kchk p a, kchk p b with
      | some A, some B => guardR p.wlo p.whi (subStep A B c)
      | _, _ => none
  | .neg a c =>
      match kchk p a with
      | some A => guardR p.wlo p.whi (negStep A c)
      | none => none
  | .mul a b c =>
      match kchk p a, kchk p b with
      | some A, some B => guardR p.wlo p.whi (mulStep A B c)
      | _, _ => none
  | .sq a c =>
      match kchk p a with
      | some A => guardR p.wlo p.whi (sqStep A c)
      | none => none

/-- The piece holds with final bound `bound` (scale `2^-1088`). -/
def kcheckPiece (p : KPiece) (bound : Int) : Bool :=
  match kchk p p.tree with
  | some N => decide (N.e ≤ bound)
  | none => false

/-! ## Soundness -/

/-- A word of `[wlo, whi]`. -/
def InRange (wlo whi y : Int) : Prop := wlo ≤ y ∧ y ≤ whi

/-- No node's word leaves `[wlo, whi]`. -/
def KNoOverflow (wlo whi : Int) (x : Nat → Int) : KTree → Prop
  | .var i _ => InRange wlo whi (x i)
  | .const k _ _ _ => InRange wlo whi k
  | .add a b c => KNoOverflow wlo whi x a ∧ KNoOverflow wlo whi x b ∧ InRange wlo whi (kword x (.add a b c))
  | .sub a b c => KNoOverflow wlo whi x a ∧ KNoOverflow wlo whi x b ∧ InRange wlo whi (kword x (.sub a b c))
  | .neg a c => KNoOverflow wlo whi x a ∧ InRange wlo whi (kword x (.neg a c))
  | .mul a b c => KNoOverflow wlo whi x a ∧ KNoOverflow wlo whi x b ∧ InRange wlo whi (kword x (.mul a b c))
  | .sq a c => KNoOverflow wlo whi x a ∧ InRange wlo whi (kword x (.sq a c))

private theorem icP' : ic P * ulpp 68 = 1 := FxSym.ic_pow16 68

theorem mant_add (a b : Int) : mant (a + b) = mant a + mant b := by
  rw [mant_sc, mant_sc, mant_sc, Int.add_mul, sc_add]

theorem mant_sub (a b : Int) : mant (a - b) = mant a - mant b := by
  rw [show a - b = a + -b by omega, mant_add, mant_neg]
  mach_mpoly [mant a, mant b]

/-- A number at scale `2^-1088` times an integer is that product, at the same scale. -/
theorem sc_mul_ic (a d : Int) : sc a * ic d = sc (a * d) := by
  unfold sc
  rw [ic_mul]
  mach_mpoly [ic a, ic d, ulpp 68]

/-- `ic n` is `n · P` at scale `2^-1088`. -/
theorem ic_eq_sc (n : Int) : ic n = sc (n * P) := by
  unfold sc
  rw [ic_mul, mul_assoc, icP', mul_one_ax]

theorem ic_pos {d : Int} (h : 0 < d) : (0 : Real) < ic d := by
  have k : ic 1 ≤ ic d := ic_le (by omega)
  rw [ic_one] at k
  exact lt_of_lt_of_le zero_lt_one_ax k

theorem abs_sc_le (z : Int) : abs (sc z) ≤ sc (iabs z) := by
  apply abs_le_of
  · exact sc_le (le_iabs z)
  · rw [← sc_neg]
    exact sc_le (neg_le_iabs z)

theorem guardR_some {wlo whi : Int} {o : Option Enc} {N : Enc} (h : guardR wlo whi o = some N) :
    o = some N ∧ inRange wlo whi N = true := by
  unfold guardR at h
  split at h
  · split at h
    · cases h
      exact ⟨rfl, by assumption⟩
    · cases h
  · cases h

/-- A node whose computed range is inside `[wlo, whi]` has a word there. -/
theorem inRange_of_holds {wlo whi : Int} {N : Enc} {X : Real} {y : Int} (h : Holds N X y)
    (hf : inRange wlo whi N = true) : InRange wlo whi y := by
  simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨h1, h2, he⟩ := h
  have up : mant y - X ≤ sc N.e := le_trans (le_abs_self _) he
  have dn : -(mant y - X) ≤ sc N.e := le_trans (neg_le_abs _) he
  constructor
  · apply le_of_mant_le
    have k : X - sc N.e ≤ mant y := by
      have := add_le_add_both dn (le_refl (mant y - sc N.e))
      have e1 : -(mant y - X) + (mant y - sc N.e) = X - sc N.e := by mach_mpoly [mant y, X, sc N.e]
      have e2 : sc N.e + (mant y - sc N.e) = mant y := by mach_mpoly [mant y, sc N.e]
      rwa [e1, e2] at this
    have k1 : sc (N.lo - N.e) ≤ X - sc N.e := by
      have := add_le_add_both h1 (le_refl (-sc N.e))
      have e1 : sc N.lo + -sc N.e = sc (N.lo - N.e) := by
        rw [show N.lo - N.e = N.lo + -N.e by omega, sc_add, sc_neg]
      have e2 : X + -sc N.e = X - sc N.e := by mach_mpoly [X, sc N.e]
      rwa [e1, e2] at this
    rw [mant_sc wlo]
    exact le_trans (sc_le hf.1) (le_trans k1 k)
  · apply le_of_mant_le
    have k : mant y ≤ X + sc N.e := by
      have := add_le_add_both up (le_refl X)
      have e1 : mant y - X + X = mant y := by mach_mpoly [mant y, X]
      have e2 : sc N.e + X = X + sc N.e := by mach_mpoly [X, sc N.e]
      rwa [e1, e2] at this
    have k1 : X + sc N.e ≤ sc (N.hi + N.e) := by
      rw [sc_add]
      exact add_le_add_both h2 (le_refl _)
    rw [mant_sc whi]
    exact le_trans k (le_trans k1 (sc_le hf.2))

theorem constStep_sound {k n d c : Int} {N : Enc} (h : constStep k n d c = some N) :
    Holds N (ic n / ic d) k := by
  unfold constStep at h
  split at h
  · rename_i hc
    obtain ⟨hd, he⟩ := hc
    cases h
    have hD := ic_pos hd
    have hX : ic n / ic d * ic d = ic n := div_mul_cancel (ne_of_gt hD)
    refine ⟨?_, ?_, ?_⟩
    · -- `d · ⌊nP/d⌋ ≤ nP`
      show sc ((n * P) / d) ≤ ic n / ic d
      apply le_of_mul_le_mul_right_pos _ hD
      rw [hX, sc_mul_ic, ic_eq_sc n, show (n * P) / d * d = d * ((n * P) / d) from Int.mul_comm _ _]
      exact sc_le (mul_ediv_le (n * P) d hd)
    · -- `nP ≤ d · ⌈nP/d⌉`
      show ic n / ic d ≤ sc (cdivBy (n * P) d)
      apply le_of_mul_le_mul_right_pos _ hD
      rw [hX, sc_mul_ic, ic_eq_sc n]
      apply sc_le
      have k := mul_ediv_le (-(n * P)) d hd
      unfold cdivBy
      rw [Int.neg_mul, Int.mul_comm (-(n * P) / d) d]
      omega
    · show abs (mant k - ic n / ic d) ≤ sc c
      apply le_of_mul_le_mul_right_pos _ hD
      have e : (mant k - ic n / ic d) * ic d = sc (k * Wd * d - n * P) := by
        rw [dsd_ring, hX, mant_sc, sc_mul_ic, ic_eq_sc n, show k * Wd * d - n * P = k * Wd * d + -(n * P) by omega,
          sc_add, sc_neg]
        mach_mpoly [sc (k * Wd * d), sc (n * P)]
      have e2 : abs (mant k - ic n / ic d) * ic d = abs ((mant k - ic n / ic d) * ic d) := by
        rw [abs_mul, abs_of_nonneg (le_of_lt hD)]
      rw [e2, e, sc_mul_ic]
      exact le_trans (abs_sc_le _) (sc_le he)
  · cases h

theorem addStep_sound {A B N : Enc} {c : Int} {Xa Xb : Real} {ya yb : Int}
    (hA : Holds A Xa ya) (hB : Holds B Xb yb) (h : addStep A B c = some N) :
    Holds N (Xa + Xb) (ya + yb) := by
  unfold addStep at h
  split at h
  · rename_i hc
    cases h
    obtain ⟨a1, a2, ae⟩ := hA
    obtain ⟨b1, b2, be⟩ := hB
    refine ⟨?_, ?_, ?_⟩
    · show sc (A.lo + B.lo) ≤ Xa + Xb
      rw [sc_add]
      exact add_le_add_both a1 b1
    · show Xa + Xb ≤ sc (A.hi + B.hi)
      rw [sc_add]
      exact add_le_add_both a2 b2
    · show abs (mant (ya + yb) - (Xa + Xb)) ≤ sc c
      rw [mant_add, show mant ya + mant yb - (Xa + Xb) = (mant ya - Xa) + (mant yb - Xb) by
        mach_mpoly [mant ya, mant yb, Xa, Xb]]
      refine le_trans (abs_add _ _) (le_trans (add_le_add_both ae be) ?_)
      rw [← sc_add]
      exact sc_le hc
  · cases h

theorem subStep_sound {A B N : Enc} {c : Int} {Xa Xb : Real} {ya yb : Int}
    (hA : Holds A Xa ya) (hB : Holds B Xb yb) (h : subStep A B c = some N) :
    Holds N (Xa - Xb) (ya - yb) := by
  unfold subStep at h
  split at h
  · rename_i hc
    cases h
    obtain ⟨a1, a2, ae⟩ := hA
    obtain ⟨b1, b2, be⟩ := hB
    refine ⟨?_, ?_, ?_⟩
    · show sc (A.lo - B.hi) ≤ Xa - Xb
      rw [show A.lo - B.hi = A.lo + -B.hi by omega, sc_add, sc_neg,
        show Xa - Xb = Xa + -Xb by mach_mpoly [Xa, Xb]]
      exact add_le_add_both a1 (neg_le_neg b2)
    · show Xa - Xb ≤ sc (A.hi - B.lo)
      rw [show A.hi - B.lo = A.hi + -B.lo by omega, sc_add, sc_neg,
        show Xa - Xb = Xa + -Xb by mach_mpoly [Xa, Xb]]
      exact add_le_add_both a2 (neg_le_neg b1)
    · show abs (mant (ya - yb) - (Xa - Xb)) ≤ sc c
      rw [mant_sub, show mant ya - mant yb - (Xa - Xb) = (mant ya - Xa) + -(mant yb - Xb) by
        mach_mpoly [mant ya, mant yb, Xa, Xb]]
      refine le_trans (abs_add _ _) ?_
      rw [abs_neg]
      refine le_trans (add_le_add_both ae be) ?_
      rw [← sc_add]
      exact sc_le hc
  · cases h

private theorem neg_nonneg' {a : Real} (h : a ≤ 0) : 0 ≤ -a := by
  have k := neg_le_neg h
  rwa [show -(0 : Real) = 0 by mach_mpoly [], ] at k

theorem sqStep_sound {A N : Enc} {c : Int} {Xa : Real} {ya : Int}
    (hA : Holds A Xa ya) (h : sqStep A c = some N) : Holds N (Xa * Xa) (ya * ya / 65536) := by
  unfold sqStep at h
  split at h
  · rename_i hreq
    cases h
    have hM : mulStep A A c = some ⟨fdiv (cornerLo A A), cdiv (cornerHi A A), c⟩ := by
      unfold mulStep
      rw [if_pos hreq]
    have H := mulStep_sound hA hA hM
    obtain ⟨a1, a2, _⟩ := hA
    refine ⟨?_, ?_, H.2.2⟩
    · show sc (sqrLo A) ≤ Xa * Xa
      unfold sqrLo
      split
      · rename_i h0
        have s0 : 0 ≤ sc A.lo := sc_nonneg h0
        have k : sc A.lo * sc A.lo ≤ Xa * Xa := mul_le_mul' a1 a1 s0 (le_trans s0 a1)
        rw [sc_mul] at k
        exact le_trans (sc_fdiv_le _) k
      · split
        · rename_i _ h1
          have s1 : 0 ≤ -sc A.hi := neg_nonneg' (sc_nonpos h1)
          have k : (-sc A.hi) * (-sc A.hi) ≤ (-Xa) * (-Xa) :=
            mul_le_mul' (neg_le_neg a2) (neg_le_neg a2) s1 (le_trans s1 (neg_le_neg a2))
          rw [show (-sc A.hi) * (-sc A.hi) = sc A.hi * sc A.hi by mach_mpoly [sc A.hi],
            show (-Xa) * (-Xa) = Xa * Xa by mach_mpoly [Xa], sc_mul] at k
          exact le_trans (sc_fdiv_le _) k
        · rw [sc_zero]
          exact mul_self_nonneg Xa
    · show Xa * Xa ≤ sc (cdiv (supAbs A.lo A.hi * supAbs A.lo A.hi))
      have hb := abs_le_supAbs a1 a2
      have k : abs Xa * abs Xa ≤ sc (supAbs A.lo A.hi) * sc (supAbs A.lo A.hi) :=
        mul_le_mul' hb hb (abs_nonneg _) (le_trans (abs_nonneg _) hb)
      rw [sc_mul] at k
      refine le_trans ?_ (le_trans k (le_sc_cdiv _))
      rw [← abs_mul]
      exact le_abs_self _
  · cases h

/-- **The checker is sound.** At every input word of the piece's box, every node checked holds: its exact value is
in its enclosure, its word within its claim of it, and no word leaves `[wlo, whi]`. -/
theorem kchk_sound (p : KPiece) {x : Nat → Int} (hx : InBox p.box x) :
    ∀ (t : KTree) (N : Enc), kchk p t = some N →
      Holds N (kexact x t) (kword x t) ∧ KNoOverflow p.wlo p.whi x t := by
  intro t
  induction t with
  | var i c =>
      intro N h
      cases hb : boxGet p.box i with
      | none => simp [kchk, hb] at h
      | some b =>
          simp only [kchk, hb] at h
          obtain ⟨hs, hf⟩ := guardR_some h
          have hb' := hx i b hb
          have H := varStep_sound hb'.1 hb'.2 hs
          exact ⟨H, inRange_of_holds H hf⟩
  | const k n d c =>
      intro N h
      simp only [kchk] at h
      obtain ⟨hs, hf⟩ := guardR_some h
      have H := constStep_sound hs
      exact ⟨H, inRange_of_holds H hf⟩
  | add a b c iha ihb =>
      intro N h
      cases ha : kchk p a with
      | none => simp [kchk, ha] at h
      | some A =>
          cases hb : kchk p b with
          | none => simp [kchk, ha, hb] at h
          | some B =>
              simp only [kchk, ha, hb] at h
              obtain ⟨hs, hf⟩ := guardR_some h
              obtain ⟨HA, NA⟩ := iha A ha
              obtain ⟨HB, NB⟩ := ihb B hb
              have H := addStep_sound HA HB hs
              exact ⟨H, NA, NB, inRange_of_holds H hf⟩
  | sub a b c iha ihb =>
      intro N h
      cases ha : kchk p a with
      | none => simp [kchk, ha] at h
      | some A =>
          cases hb : kchk p b with
          | none => simp [kchk, ha, hb] at h
          | some B =>
              simp only [kchk, ha, hb] at h
              obtain ⟨hs, hf⟩ := guardR_some h
              obtain ⟨HA, NA⟩ := iha A ha
              obtain ⟨HB, NB⟩ := ihb B hb
              have H := subStep_sound HA HB hs
              exact ⟨H, NA, NB, inRange_of_holds H hf⟩
  | neg a c iha =>
      intro N h
      cases ha : kchk p a with
      | none => simp [kchk, ha] at h
      | some A =>
          simp only [kchk, ha] at h
          obtain ⟨hs, hf⟩ := guardR_some h
          obtain ⟨HA, NA⟩ := iha A ha
          have H := negStep_sound HA hs
          exact ⟨H, NA, inRange_of_holds H hf⟩
  | mul a b c iha ihb =>
      intro N h
      cases ha : kchk p a with
      | none => simp [kchk, ha] at h
      | some A =>
          cases hb : kchk p b with
          | none => simp [kchk, ha, hb] at h
          | some B =>
              simp only [kchk, ha, hb] at h
              obtain ⟨hs, hf⟩ := guardR_some h
              obtain ⟨HA, NA⟩ := iha A ha
              obtain ⟨HB, NB⟩ := ihb B hb
              have H := mulStep_sound HA HB hs
              exact ⟨H, NA, NB, inRange_of_holds H hf⟩
  | sq a c iha =>
      intro N h
      cases ha : kchk p a with
      | none => simp [kchk, ha] at h
      | some A =>
          simp only [kchk, ha] at h
          obtain ⟨hs, hf⟩ := guardR_some h
          obtain ⟨HA, NA⟩ := iha A ha
          have H := sqStep_sound HA hs
          exact ⟨H, NA, inRange_of_holds H hf⟩

/-- **A checked piece is a bound.** If `kcheckPiece p bound` returns `true`, then at every input word of the box
Forge's model is within `bound` (scale `2^-1088`) of the exact value, and no node's word leaves `[wlo, whi]`. -/
theorem kcheckPiece_sound {p : KPiece} {bound : Int} (h : kcheckPiece p bound = true) {x : Nat → Int}
    (hx : InBox p.box x) :
    abs (mant (kword x p.tree) - kexact x p.tree) ≤ sc bound ∧ KNoOverflow p.wlo p.whi x p.tree := by
  cases hN : kchk p p.tree with
  | none => simp [kcheckPiece, hN] at h
  | some N =>
      simp only [kcheckPiece, hN, decide_eq_true_eq] at h
      obtain ⟨H, NO⟩ := kchk_sound p hx p.tree N hN
      exact ⟨le_trans H.2.2 (sc_le h), NO⟩

/-! ## A whole certificate -/

theorem kNoOverflow_shape (wlo whi : Int) (x : Nat → Int) :
    ∀ t : KTree, KNoOverflow wlo whi x (shape t) ↔ KNoOverflow wlo whi x t
  | .var _ _ => Iff.rfl
  | .const _ _ _ _ => Iff.rfl
  | .add a b _ => by
      simp only [shape, KNoOverflow, kword, kword_shape, kNoOverflow_shape wlo whi x a,
        kNoOverflow_shape wlo whi x b]
  | .sub a b _ => by
      simp only [shape, KNoOverflow, kword, kword_shape, kNoOverflow_shape wlo whi x a,
        kNoOverflow_shape wlo whi x b]
  | .neg a _ => by simp only [shape, KNoOverflow, kword, kword_shape, kNoOverflow_shape wlo whi x a]
  | .mul a b _ => by
      simp only [shape, KNoOverflow, kword, kword_shape, kNoOverflow_shape wlo whi x a,
        kNoOverflow_shape wlo whi x b]
  | .sq a _ => by simp only [shape, KNoOverflow, kword, kword_shape, kNoOverflow_shape wlo whi x a]

/-- The tree's leaves cover `box`: what reaches a leaf lies in its piece's box (as `CertCheck.covers`). -/
def kcovers (ts : List (KPiece × Int)) : Split → List (Int × Int) → Bool
  | .leaf i, box =>
      match nth? ts i with
      | some q => boxSub box q.1.box
      | none => false
  | .node a m l r, box =>
      kcovers ts l (setAt box a (fun b => (b.1, m))) && kcovers ts r (setAt box a (fun b => (m + 1, b.2)))

theorem kcovers_sound (ts : List (KPiece × Int)) : ∀ (s : Split) (box : List (Int × Int)) (x : Nat → Int),
    kcovers ts s box = true → InBox box x → ∃ q ∈ ts, InBox q.1.box x
  | .leaf i, box, x, h, hx => by
      simp only [kcovers] at h
      cases hq : nth? ts i with
      | none => simp [hq] at h
      | some q =>
          simp only [hq] at h
          exact ⟨q, nth?_mem ts i q hq, inBox_of_boxSub h hx⟩
  | .node a m l r, box, x, h, hx => by
      simp only [kcovers, Bool.and_eq_true] at h
      rcases Int.lt_or_le m (x a) with hr | hl
      · exact kcovers_sound ts r _ x h.2 (inBox_setLo hx (by omega))
      · exact kcovers_sound ts l _ x h.1 (inBox_setHi hx hl)

/-- Every piece checks with a bound at most `B`, computes `T` (its claims aside) and is at the words `[wlo, whi]`. -/
def allKCheck (ts : List (KPiece × Int)) (T : KTree) (wlo whi B : Int) : Bool :=
  ts.all fun q => kcheckPiece q.1 q.2 && decide (q.2 ≤ B) && decide (shape q.1.tree = T) &&
    decide (q.1.wlo = wlo) && decide (q.1.whi = whi)

/-- **A certificate whose pieces check and cover the box is a bound over the whole box.** At every input word `x` of
the box, Forge's fixed-point model of `T` is within `B` (scale `2^-1088`) of `T`'s exact value, and no node's word
leaves `[wlo, whi]`. -/
theorem kcertificate_sound {ts : List (KPiece × Int)} {s : Split} {box : List (Int × Int)} {T : KTree}
    {wlo whi B : Int} (hc : allKCheck ts T wlo whi B = true) (hv : kcovers ts s box = true)
    {x : Nat → Int} (hx : InBox box x) :
    abs (mant (kword x T) - kexact x T) ≤ sc B ∧ KNoOverflow wlo whi x T := by
  obtain ⟨q, hq, hin⟩ := kcovers_sound ts s box x hv hx
  have h1 := (List.all_eq_true.mp hc) q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨⟨hck, hb⟩, hs⟩, hlo⟩, hhi⟩ := h1
  obtain ⟨H, NO⟩ := kcheckPiece_sound hck hin
  rw [← hs, kword_shape, kexact_shape, kNoOverflow_shape, ← hlo, ← hhi]
  exact ⟨le_trans H (sc_le hb), NO⟩

end CertCheck
end Real
end MachLib
