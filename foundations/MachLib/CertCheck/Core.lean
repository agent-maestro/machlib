import MachLib.FixedPointNetInterval

/-!
# A fixed-point error certificate, re-decided by the kernel (Forge's LEAN_CHECKER_PLAN, G1)

Forge certifies a kernel's fixed-point error by interval analysis: for each node of the computation, an enclosure of
its exact value and a claimed bound on how far the datapath's word can be from it. The certificate is data. This
file is a checker for it, computable, so `decide +kernel` runs it on a concrete certificate, and its soundness is
proved once (Forge's RULINGS LC2, decision K2 (i)): a returned `true` is a theorem about every input word of a box.

**What is checked, and against what (K3).** Each node's claim is held to the requirement its rule computes from its
children's enclosures and claims, exactly: numbers are integers at scale `2^-1088`, enclosures are rounded outward,
and there is no tolerance. The model is Forge's fixed-point semantics at Q8.16 (`docs/FIXED_POINT_SEMANTICS.md` in
Forge): input words, word negation, a multiply floored by `/ 65536` (`Int` division by a positive number is floor),
a divide as the reciprocal module's word followed by that multiply, and `exp` as the exp module's word. The modules
are arbitrary functions `Int → Int`: a theorem here holds for ANY module meeting the contract the certificate names
(the words it was measured over and its bound), which is the certificate's own premise.

**Where the rest is.** Soundness is proved here for `var`, `neg` and `mul`, and `chk_sound` takes the `div` and
`exp` rules' soundness as the propositions `DivSound` and `ExpSound`. They are theorems in `CertCheck.Rules`
(`divSound`, `expSound`, with `CertCheck.ExpBounds`'s bounds on `exp`), and `checkPiece_sound'` there needs neither.
A whole piecewise certificate, its pieces covering its box, is `CertCheck.Cover`; a specimen showing the contracts can
be met is `CertCheck.Specimen`; thermal_settle's certificate is `CertCheck.ThermalSettle` (generated).

**No axiom is added; no `native_decide`.** Words are `Int`, floor is `Int` division, as in `FixedPointNet`.
-/

namespace MachLib
namespace Real
namespace CertCheck

open FxSym (pow16 ulpp)

/-! ## Numbers: integers at scale `2^-1088` -/

/-- `2^1088`. A number `n : Int` denotes `n · 2^-1088`: every binary64, down to the least subnormal `2^-1074`, is one, so a certificate's recorded values are read exactly. -/
def P : Int := pow16 68

/-- `2^1072`: the word `w`, whose value is `w · 2^-16`, is the number `w · Wd`. -/
def Wd : Int := pow16 67

/-- The value of a number. -/
noncomputable def sc (n : Int) : Real := ic n * ulpp 68

/-- The value of a product of two numbers, at scale `2^-2176`. -/
noncomputable def sc2 (n : Int) : Real := ic n * (ulpp 68 * ulpp 68)

theorem pow16_pos : ∀ n : Nat, 0 < pow16 n
  | 0 => by decide
  | n + 1 => by
      show 0 < 65536 * pow16 n
      have := pow16_pos n
      omega

theorem P_pos : 0 < P := pow16_pos 68

theorem Wd_pos : 0 < Wd := pow16_pos 67

private theorem ulpp8_nonneg : 0 ≤ ulpp 68 := FxSym.ulpp_nonneg 68

private theorem ulpp88_nonneg : 0 ≤ ulpp 68 * ulpp 68 := mul_nonneg ulpp8_nonneg ulpp8_nonneg

private theorem icP : ic P * ulpp 68 = 1 := FxSym.ic_pow16 68

theorem ic_zero : ic 0 = 0 := by
  have h : ic ((0 : Nat) : Int) = natCast 0 := ic_ofNat 0
  rw [natCast_zero] at h
  exact h

theorem ic_one : ic 1 = 1 := by
  have h : ic ((1 : Nat) : Int) = natCast 1 := ic_ofNat 1
  rw [show (1 : Nat) = 0 + 1 from rfl, natCast_succ, natCast_zero] at h
  rw [show ((0 + 1 : Nat) : Int) = 1 from rfl] at h
  rw [h]
  mach_ring

theorem ic_neg (a : Int) : ic (-a) = -ic a := by
  have z : ic a + ic (-a) = 0 := by
    rw [← ic_add, show a + -a = 0 by omega]
    exact ic_zero
  calc ic (-a) = (ic a + ic (-a)) - ic a := by mach_mpoly [ic a, ic (-a)]
    _ = 0 - ic a := by rw [z]
    _ = -ic a := by mach_ring

theorem sc_le {a b : Int} (h : a ≤ b) : sc a ≤ sc b :=
  mul_le_mul_of_nonneg_right (ic_le h) ulpp8_nonneg

theorem sc2_le {a b : Int} (h : a ≤ b) : sc2 a ≤ sc2 b :=
  mul_le_mul_of_nonneg_right (ic_le h) ulpp88_nonneg

theorem sc_zero : sc 0 = 0 := by
  unfold sc
  rw [ic_zero, zero_mul]

theorem sc_nonneg {a : Int} (h : 0 ≤ a) : 0 ≤ sc a := by
  have k := sc_le h
  rwa [sc_zero] at k

theorem sc_nonpos {a : Int} (h : a ≤ 0) : sc a ≤ 0 := by
  have k := sc_le h
  rwa [sc_zero] at k

theorem sc_add (a b : Int) : sc (a + b) = sc a + sc b := by
  unfold sc
  rw [ic_add]
  mach_mpoly [ic a, ic b, ulpp 68]

theorem sc_neg (a : Int) : sc (-a) = -sc a := by
  unfold sc
  rw [ic_neg]
  mach_mpoly [ic a, ulpp 68]

theorem sc2_add (a b : Int) : sc2 (a + b) = sc2 a + sc2 b := by
  unfold sc2
  rw [ic_add]
  mach_mpoly [ic a, ic b, ulpp 68]

theorem sc_mul (a b : Int) : sc a * sc b = sc2 (a * b) := by
  unfold sc sc2
  rw [ic_mul]
  mach_mpoly [ic a, ic b, ulpp 68]

/-- A number is its product with `P`, one scale down. -/
theorem sc_eq_sc2 (a : Int) : sc a = sc2 (a * P) := by
  unfold sc sc2
  rw [ic_mul]
  have e : ic a * ic P * (ulpp 68 * ulpp 68) = ic a * ulpp 68 * (ic P * ulpp 68) := by
    mach_mpoly [ic a, ic P, ulpp 68]
  rw [e, icP, mul_one_ax]

/-- A word's value is the number `w · Wd`. -/
theorem mant_sc (w : Int) : mant w = sc (w * Wd) := FxSym.mant_scaled w 67

theorem mant_neg (w : Int) : mant (-w) = -mant w := by
  rw [mant_sc, mant_sc, Int.neg_mul, sc_neg]

/-- One `ulp` (`2^-16`, the floored multiply's error) at scale `2^-2176`. -/
theorem ulp_eq : ulp = sc2 (Wd * P) := by
  have h : mant 1 = ulp := by
    unfold mant
    rw [ic_one, one_mul_thm]
  rw [← h, mant_sc, Int.one_mul, sc_eq_sc2]

/-- Words are ordered as their values. -/
theorem le_of_mant_le {a b : Int} (h : mant a ≤ mant b) : a ≤ b := by
  rcases Int.lt_or_le b a with hlt | hge
  · exfalso
    have k : mant (b + 1) ≤ mant b := le_trans (mant_le (show b + 1 ≤ a by omega)) h
    rw [mant_add] at k
    have u : mant 1 = ulp := by
      unfold mant
      rw [ic_one, one_mul_thm]
    rw [u] at k
    have k2 := add_le_add_left k (-mant b)
    have e1 : -mant b + (mant b + ulp) = ulp := by mach_mpoly [mant b, ulp]
    have e2 : -mant b + mant b = 0 := by mach_mpoly [mant b]
    rw [e1, e2] at k2
    exact lt_irrefl_ax 0 (lt_of_lt_of_le ulp_pos k2)
  · exact hge

/-! ## Rounding to the scale -/

/-- Floor division by `P`. -/
def fdiv (m : Int) : Int := m / P

/-- Ceiling division by `P`. -/
def cdiv (m : Int) : Int := -((-m) / P)

/-- `⌈a / b⌉` for `b > 0`. -/
def cdivBy (a b : Int) : Int := -((-a) / b)

theorem mul_ediv_le (m d : Int) (hd : 0 < d) : d * (m / d) ≤ m :=
  Int.mul_ediv_self_le (show d ≠ 0 by omega)

theorem sc_fdiv_le (m : Int) : sc (fdiv m) ≤ sc2 m := by
  rw [sc_eq_sc2]
  apply sc2_le
  have := mul_ediv_le m P P_pos
  unfold fdiv
  rw [Int.mul_comm]
  exact this

theorem le_sc_cdiv (m : Int) : sc2 m ≤ sc (cdiv m) := by
  rw [sc_eq_sc2]
  apply sc2_le
  have := mul_ediv_le (-m) P P_pos
  unfold cdiv
  rw [Int.neg_mul, Int.mul_comm]
  omega

/-! ## `Int` helpers -/

def imin (a b : Int) : Int := if a ≤ b then a else b
def imax (a b : Int) : Int := if a ≤ b then b else a
def iabs (a : Int) : Int := if 0 ≤ a then a else -a

theorem imin_le_left (a b : Int) : imin a b ≤ a := by unfold imin; split <;> omega
theorem imin_le_right (a b : Int) : imin a b ≤ b := by unfold imin; split <;> omega
theorem le_imax_left (a b : Int) : a ≤ imax a b := by unfold imax; split <;> omega
theorem le_imax_right (a b : Int) : b ≤ imax a b := by unfold imax; split <;> omega
theorem le_iabs (a : Int) : a ≤ iabs a := by unfold iabs; split <;> omega
theorem neg_le_iabs (a : Int) : -a ≤ iabs a := by unfold iabs; split <;> omega

/-- `max (|lo|, |hi|)`: a bound on `|x|` over `[lo, hi]`. -/
def supAbs (lo hi : Int) : Int := imax (iabs lo) (iabs hi)

theorem hi_le_supAbs (lo hi : Int) : hi ≤ supAbs lo hi :=
  Int.le_trans (le_iabs hi) (le_imax_right _ _)

theorem neg_lo_le_supAbs (lo hi : Int) : -lo ≤ supAbs lo hi :=
  Int.le_trans (neg_le_iabs lo) (le_imax_left _ _)

/-! ## Real-number lemmas -/

private theorem rle_total (a b : Real) : a ≤ b ∨ b ≤ a := by
  rcases lt_total a b with h | h | h
  · exact Or.inl (le_of_lt h)
  · rw [h]; exact Or.inl (le_refl b)
  · exact Or.inr (le_of_lt h)

private theorem neg_neg' (a : Real) : -(-a) = a := by mach_ring

theorem mul_le_mul_of_nonpos_left' {a b c : Real} (h : a ≤ b) (hc : c ≤ 0) : c * b ≤ c * a := by
  have k := mul_le_mul_of_nonneg_left h (neg_nonneg_of_nonpos hc)
  rw [neg_mul, neg_mul] at k
  have k2 := neg_le_neg k
  rw [neg_neg', neg_neg'] at k2
  exact k2

theorem mul_le_mul_of_nonpos_right' {a b c : Real} (h : a ≤ b) (hc : c ≤ 0) : b * c ≤ a * c := by
  rw [mul_comm b c, mul_comm a c]
  exact mul_le_mul_of_nonpos_left' h hc

/-- `a c ≤ b d` from `a ≤ b`, `c ≤ d`, `0 ≤ a`, `0 ≤ d`. -/
theorem mul_le_mul' {a b c d : Real} (h1 : a ≤ b) (h2 : c ≤ d) (ha : 0 ≤ a) (hd : 0 ≤ d) : a * c ≤ b * d :=
  le_trans (mul_le_mul_of_nonneg_left h2 ha) (mul_le_mul_of_nonneg_right h1 hd)

/-- `|x| ≤ max (|lo|, |hi|)` on `[lo, hi]`. -/
theorem abs_le_supAbs {X : Real} {lo hi : Int} (h1 : sc lo ≤ X) (h2 : X ≤ sc hi) :
    abs X ≤ sc (supAbs lo hi) := by
  apply abs_le_of
  · exact le_trans h2 (sc_le (hi_le_supAbs lo hi))
  · have k : -X ≤ -sc lo := neg_le_neg h1
    rw [← sc_neg] at k
    exact le_trans k (sc_le (neg_lo_le_supAbs lo hi))

/-- A product of two enclosed reals is above any lower bound of the four corner products. -/
theorem mul_ge_of_corners {x y : Real} {a1 a2 b1 b2 L : Int}
    (hx1 : sc a1 ≤ x) (hx2 : x ≤ sc a2) (hy1 : sc b1 ≤ y) (hy2 : y ≤ sc b2)
    (c11 : L ≤ a1 * b1) (c12 : L ≤ a1 * b2) (c21 : L ≤ a2 * b1) (c22 : L ≤ a2 * b2) :
    sc2 L ≤ x * y := by
  rcases rle_total 0 y with hy | hy
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hx1 hy)
    rcases Int.le_total 0 a1 with ha | ha
    · have s := mul_le_mul_of_nonneg_left hy1 (sc_nonneg ha)
      rw [sc_mul] at s
      exact le_trans (sc2_le c11) s
    · have s := mul_le_mul_of_nonpos_left' hy2 (sc_nonpos ha)
      rw [sc_mul] at s
      exact le_trans (sc2_le c12) s
  · refine le_trans ?_ (mul_le_mul_of_nonpos_right' hx2 hy)
    rcases Int.le_total 0 a2 with ha | ha
    · have s := mul_le_mul_of_nonneg_left hy1 (sc_nonneg ha)
      rw [sc_mul] at s
      exact le_trans (sc2_le c21) s
    · have s := mul_le_mul_of_nonpos_left' hy2 (sc_nonpos ha)
      rw [sc_mul] at s
      exact le_trans (sc2_le c22) s

/-- A product of two enclosed reals is below any upper bound of the four corner products. -/
theorem mul_le_of_corners {x y : Real} {a1 a2 b1 b2 U : Int}
    (hx1 : sc a1 ≤ x) (hx2 : x ≤ sc a2) (hy1 : sc b1 ≤ y) (hy2 : y ≤ sc b2)
    (c11 : a1 * b1 ≤ U) (c12 : a1 * b2 ≤ U) (c21 : a2 * b1 ≤ U) (c22 : a2 * b2 ≤ U) :
    x * y ≤ sc2 U := by
  rcases rle_total 0 y with hy | hy
  · refine le_trans (mul_le_mul_of_nonneg_right hx2 hy) ?_
    rcases Int.le_total 0 a2 with ha | ha
    · have s := mul_le_mul_of_nonneg_left hy2 (sc_nonneg ha)
      rw [sc_mul] at s
      exact le_trans s (sc2_le c22)
    · have s := mul_le_mul_of_nonpos_left' hy1 (sc_nonpos ha)
      rw [sc_mul] at s
      exact le_trans s (sc2_le c21)
  · refine le_trans (mul_le_mul_of_nonpos_right' hx1 hy) ?_
    rcases Int.le_total 0 a1 with ha | ha
    · have s := mul_le_mul_of_nonneg_left hy2 (sc_nonneg ha)
      rw [sc_mul] at s
      exact le_trans s (sc2_le c12)
    · have s := mul_le_mul_of_nonpos_left' hy1 (sc_nonpos ha)
      rw [sc_mul] at s
      exact le_trans s (sc2_le c11)

/-! ## Enclosures, contracts, and the rules -/

/-- A node's enclosure `[lo, hi]` of its exact value and its claimed error `e`, at scale `2^-1088`. -/
structure Enc where
  lo : Int
  hi : Int
  e : Int

/-- The node's facts at one input: its exact value `X` is in `[lo, hi]`, and its word `y` is within `e` of it. -/
def Holds (N : Enc) (X : Real) (y : Int) : Prop :=
  sc N.lo ≤ X ∧ X ≤ sc N.hi ∧ abs (mant y - X) ≤ sc N.e

/-- A module's contract, as the certificate names it: the words it was measured over and its bound. -/
structure Contract where
  wlo : Int
  whi : Int
  bound : Int

/-- The exp module `E` meets contract `C`: within `C.bound` of `exp` at every word it was measured over. -/
def ExpMeets (E : Int → Int) (C : Contract) : Prop :=
  ∀ w, C.wlo ≤ w → w ≤ C.whi → abs (mant (E w) - MachLib.Real.exp (mant w)) ≤ sc C.bound

/-- The reciprocal module `R` meets contract `C`. -/
def RecMeets (R : Int → Int) (C : Contract) : Prop :=
  ∀ w, C.wlo ≤ w → w ≤ C.whi → abs (mant (R w) - 1 / mant w) ≤ sc C.bound

/-- Every word within `e` of a value in `[lo, hi]` is one of the contract's words. -/
def fedIn (C : Contract) (lo hi e : Int) : Bool :=
  decide ((C.wlo - 1) * Wd < lo - e) && decide (hi + e < (C.whi + 1) * Wd)

/-- An input: its word box, no error. -/
def varStep (b : Int × Int) (c : Int) : Option Enc :=
  if 0 ≤ c then some ⟨b.1 * Wd, b.2 * Wd, c⟩ else none

/-- `neg`: exact; the claim covers the operand's. -/
def negStep (A : Enc) (c : Int) : Option Enc :=
  if A.e ≤ c then some ⟨-A.hi, -A.lo, c⟩ else none

def cornerLo (A B : Enc) : Int :=
  imin (imin (A.lo * B.lo) (A.lo * B.hi)) (imin (A.hi * B.lo) (A.hi * B.hi))

def cornerHi (A B : Enc) : Int :=
  imax (imax (A.lo * B.lo) (A.lo * B.hi)) (imax (A.hi * B.lo) (A.hi * B.hi))

/-- Forge's `mul` rule, `|a| e_b + |b| e_a + e_a e_b + q`, at scale `2^-2176`. -/
def mulReq (A B : Enc) : Int :=
  supAbs A.lo A.hi * B.e + supAbs B.lo B.hi * A.e + A.e * B.e + Wd * P

/-- `mul`: the corner enclosure, rounded outward; the claim at least the rule's requirement. -/
def mulStep (A B : Enc) (c : Int) : Option Enc :=
  if mulReq A B ≤ c * P then some ⟨fdiv (cornerLo A B), cdiv (cornerHi A B), c⟩ else none

/-- `1 / b` over a positive `[lo, hi]`, rounded outward, as an enclosure with no error. -/
def recEnc (B : Enc) : Enc := ⟨(P * P) / B.hi, cdivBy (P * P) B.lo, 0⟩

/-- Forge's `div` rule, `a / b` as `a` times the reciprocal module's word: with `e_r = e_b / (b_l (b_l - e_b)) + e_R`
(the divisor's error carried through `1/x`, plus the module's bound), the claim must cover
`|a| e_r + e_a / b_l + e_a e_r + q`. Cleared of denominators by `P² D`, `D = b_l (b_l - e_b) > 0`. The divisor must be
positive, and every word it can compute to inside the module's contract. -/
def divStep (A B : Enc) (C : Contract) (c : Int) : Option Enc :=
  if decide (0 < B.lo - B.e) && fedIn C B.lo B.hi B.e &&
      decide (Wd * P * ((B.lo - B.e) * B.lo)
          + (supAbs A.lo A.hi + A.e) * (C.bound * ((B.lo - B.e) * B.lo) + B.e * (P * P))
          + A.e * (P * P) * (B.lo - B.e)
        ≤ c * P * ((B.lo - B.e) * B.lo))
  then some ⟨fdiv (cornerLo A (recEnc B)), cdiv (cornerHi A (recEnc B)), c⟩
  else none

/-! ## `exp`, computed (its bounds are proved at G2, `CertCheck.ExpBounds`)

`exp s = exp (s / 2^128) ^ (2^128)`. The tangent line `1 + x ≤ exp x` gives `exp x ≥ 1 + x` and, at `-x`,
`exp x ≤ 1 / (1 - x)` for `x < 1`; at `x = s / 2^128` both are within about `x²` of `exp x`, so after 128 squarings
within about `s² / 2^128` relative: `2^-122` at `|s| ≤ 7`. Each square is rounded to the scale (down for the lower
bound, up for the upper), and the bases are rounded the same way. Nothing here uses a series. -/

/-- `2^128`, the number of halvings. -/
def Q : Int := pow16 8

/-- Square `k` times, each square floored to the scale. -/
def sqLo : Nat → Int → Int
  | 0, b => b
  | k + 1, b => sqLo k (b * b / P)

/-- Square `k` times, each square ceiled to the scale. -/
def sqHi : Nat → Int → Int
  | 0, u => u
  | k + 1, u => sqHi k (cdivBy (u * u) P)

/-- A lower bound on `P · exp(z / P)`: `(1 + z / (2^128 P))` floored, squared 128 times; `0` if that base is
negative (never, for `z / P > -2^128`). -/
def expLo (z : Int) : Int :=
  if 0 ≤ P + z / Q then sqLo 128 (P + z / Q) else 0

/-- An upper bound on `P · exp(z / P)`: `1 / (1 - z / (2^128 P))` ceiled, squared 128 times; none if
`z / P ≥ 2^128`. -/
def expHi (z : Int) : Option Int :=
  if 0 < P - cdivBy z Q then some (sqHi 128 (cdivBy (P * P) (P - cdivBy z Q))) else none

/-- Forge's `exp` rule: `|exp(x̃) - exp(x)| ≤ exp(max(x, x̃)) |x̃ - x|`, and `x̃ ≤ a_hi + e_a`, plus the module's bound:
the claim must cover `exp_hi(a_hi + e_a) e_a + e_E`. Every word the argument can compute to must be one of the
contract's. -/
def expStep (A : Enc) (C : Contract) (c : Int) : Option Enc :=
  match expHi (A.hi + A.e), expHi A.hi with
  | some EH, some H =>
      if fedIn C A.lo A.hi A.e && decide (EH * A.e + C.bound * P ≤ c * P)
      then some ⟨expLo A.lo, H, c⟩ else none
  | _, _ => none

/-! ## The computation, its exact value, and the checker -/

/-- A certificate's computation as a tree, each node carrying its claimed error (scale `2^-1088`). -/
inductive CTree where
  | var (i : Nat) (c : Int)
  | neg (a : CTree) (c : Int)
  | mul (a b : CTree) (c : Int)
  | div (a b : CTree) (c : Int)
  | exp (a : CTree) (c : Int)

/-- Forge's fixed-point model: the word at the root, given the exp module `E`, the reciprocal module `R` and the
input words `x`. -/
def word (E R : Int → Int) (x : Nat → Int) : CTree → Int
  | .var i _ => x i
  | .neg a _ => -word E R x a
  | .mul a b _ => word E R x a * word E R x b / 65536
  | .div a b _ => word E R x a * R (word E R x b) / 65536
  | .exp a _ => E (word E R x a)

/-- The exact value over the reals, at the input words' values. -/
noncomputable def exact (x : Nat → Int) : CTree → Real
  | .var i _ => mant (x i)
  | .neg a _ => -exact x a
  | .mul a b _ => exact x a * exact x b
  | .div a b _ => exact x a / exact x b
  | .exp a _ => MachLib.Real.exp (exact x a)

/-- The `i`th entry of a box, by recursion (so its update lemmas are proved here). -/
def boxGet : List (Int × Int) → Nat → Option (Int × Int)
  | [], _ => none
  | b :: _, 0 => some b
  | _ :: l, n + 1 => boxGet l n

/-- One piece of a certificate: its box of input words, the two contracts it rests on, its computation. -/
structure Piece where
  box : List (Int × Int)
  expC : Contract
  recC : Contract
  tree : CTree

/-- Every word within `e` of `[lo, hi]` is a Q8.16 word. -/
def inFmt (N : Enc) : Bool :=
  decide (-8388608 * Wd ≤ N.lo - N.e) && decide (N.hi + N.e ≤ 8388607 * Wd)

def guardFmt (o : Option Enc) : Option Enc :=
  match o with
  | some N => if inFmt N = true then some N else none
  | none => none

/-- The checker. `none` proves nothing. -/
def chk (p : Piece) : CTree → Option Enc
  | .var i c =>
      match boxGet p.box i with
      | some b => guardFmt (varStep b c)
      | none => none
  | .neg a c =>
      match chk p a with
      | some A => guardFmt (negStep A c)
      | none => none
  | .mul a b c =>
      match chk p a, chk p b with
      | some A, some B => guardFmt (mulStep A B c)
      | _, _ => none
  | .div a b c =>
      match chk p a, chk p b with
      | some A, some B => guardFmt (divStep A B p.recC c)
      | _, _ => none
  | .exp a c =>
      match chk p a with
      | some A => guardFmt (expStep A p.expC c)
      | none => none

/-- The piece holds with final bound `bound` (scale `2^-1088`). -/
def checkPiece (p : Piece) (bound : Int) : Bool :=
  match chk p p.tree with
  | some N => decide (N.e ≤ bound)
  | none => false

/-! ## Soundness -/

/-- A Q8.16 word. -/
def InQ (y : Int) : Prop := -8388608 ≤ y ∧ y ≤ 8388607

/-- No node's word leaves Q8.16. -/
def NoOverflow (E R : Int → Int) (x : Nat → Int) : CTree → Prop
  | .var i _ => InQ (x i)
  | .neg a c => NoOverflow E R x a ∧ InQ (word E R x (.neg a c))
  | .mul a b c => NoOverflow E R x a ∧ NoOverflow E R x b ∧ InQ (word E R x (.mul a b c))
  | .div a b c => NoOverflow E R x a ∧ NoOverflow E R x b ∧ InQ (word E R x (.div a b c))
  | .exp a c => NoOverflow E R x a ∧ InQ (word E R x (.exp a c))

/-- The input words lie in the box. -/
def InBox (box : List (Int × Int)) (x : Nat → Int) : Prop :=
  ∀ (i : Nat) (b : Int × Int), boxGet box i = some b → b.1 ≤ x i ∧ x i ≤ b.2

/-- The `div` rule is sound. Proved at G3. -/
def DivSound : Prop :=
  ∀ (R : Int → Int) (C : Contract) (A B N : Enc) (c : Int) (Xa Xb : Real) (ya yb : Int),
    RecMeets R C → Holds A Xa ya → Holds B Xb yb → divStep A B C c = some N →
    Holds N (Xa / Xb) (ya * R yb / 65536)

/-- The `exp` rule is sound. Proved at G3, from G2's bounds. -/
def ExpSound : Prop :=
  ∀ (E : Int → Int) (C : Contract) (A N : Enc) (c : Int) (Xa : Real) (ya : Int),
    ExpMeets E C → Holds A Xa ya → expStep A C c = some N → Holds N (MachLib.Real.exp Xa) (E ya)

private theorem e_nonneg {N : Enc} {X : Real} {y : Int} (h : Holds N X y) : 0 ≤ sc N.e :=
  le_trans (abs_nonneg _) h.2.2

theorem varStep_sound {b : Int × Int} {c : Int} {N : Enc} {w : Int} (h1 : b.1 ≤ w) (h2 : w ≤ b.2)
    (h : varStep b c = some N) : Holds N (mant w) w := by
  unfold varStep at h
  split at h
  · rename_i hc
    cases h
    refine ⟨?_, ?_, ?_⟩
    · rw [mant_sc]
      exact sc_le (Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt Wd_pos))
    · rw [mant_sc]
      exact sc_le (Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt Wd_pos))
    · rw [show mant w - mant w = (0 : Real) by mach_mpoly [mant w], abs_zero]
      exact sc_nonneg hc
  · cases h

theorem negStep_sound {A N : Enc} {c : Int} {Xa : Real} {ya : Int} (hA : Holds A Xa ya)
    (h : negStep A c = some N) : Holds N (-Xa) (-ya) := by
  unfold negStep at h
  split at h
  · rename_i hc
    cases h
    obtain ⟨a1, a2, ae⟩ := hA
    refine ⟨?_, ?_, ?_⟩
    · show sc (-A.hi) ≤ -Xa
      rw [sc_neg]
      exact neg_le_neg a2
    · show -Xa ≤ sc (-A.lo)
      rw [sc_neg]
      exact neg_le_neg a1
    · show abs (mant (-ya) - -Xa) ≤ sc c
      rw [mant_neg, show -mant ya - -Xa = -(mant ya - Xa) by mach_mpoly [mant ya, Xa], abs_neg]
      exact le_trans ae (sc_le hc)
  · cases h

theorem mulStep_sound {A B N : Enc} {c : Int} {Xa Xb : Real} {ya yb : Int}
    (hA : Holds A Xa ya) (hB : Holds B Xb yb) (h : mulStep A B c = some N) :
    Holds N (Xa * Xb) (ya * yb / 65536) := by
  unfold mulStep at h
  split at h
  · rename_i hreq
    cases h
    have heA := e_nonneg hA
    have heB := e_nonneg hB
    obtain ⟨a1, a2, ae⟩ := hA
    obtain ⟨b1, b2, be⟩ := hB
    refine ⟨?_, ?_, ?_⟩
    · show sc (fdiv (cornerLo A B)) ≤ Xa * Xb
      refine le_trans (sc_fdiv_le _) (mul_ge_of_corners a1 a2 b1 b2 ?_ ?_ ?_ ?_) <;> unfold cornerLo
      · exact Int.le_trans (imin_le_left _ _) (imin_le_left _ _)
      · exact Int.le_trans (imin_le_left _ _) (imin_le_right _ _)
      · exact Int.le_trans (imin_le_right _ _) (imin_le_left _ _)
      · exact Int.le_trans (imin_le_right _ _) (imin_le_right _ _)
    · show Xa * Xb ≤ sc (cdiv (cornerHi A B))
      refine le_trans (mul_le_of_corners a1 a2 b1 b2 ?_ ?_ ?_ ?_) (le_sc_cdiv _) <;> unfold cornerHi
      · exact Int.le_trans (le_imax_left _ _) (le_imax_left _ _)
      · exact Int.le_trans (le_imax_right _ _) (le_imax_left _ _)
      · exact Int.le_trans (le_imax_left _ _) (le_imax_right _ _)
      · exact Int.le_trans (le_imax_right _ _) (le_imax_right _ _)
    · show abs (mant (ya * yb / 65536) - Xa * Xb) ≤ sc c
      have hf := mant_floor_residue ya yb
      have hsplit : mant (ya * yb / 65536) - Xa * Xb
          = (mant (ya * yb / 65536) - mant ya * mant yb)
            + (Xa * (mant yb - Xb) + Xb * (mant ya - Xa) + (mant ya - Xa) * (mant yb - Xb)) := by
        mach_mpoly [mant (ya * yb / 65536), mant ya, mant yb, Xa, Xb]
      have tA : abs (Xa * (mant yb - Xb)) ≤ sc (supAbs A.lo A.hi) * sc B.e := by
        rw [abs_mul]
        exact mul_le_mul' (abs_le_supAbs a1 a2) be (abs_nonneg _) heB
      have tB : abs (Xb * (mant ya - Xa)) ≤ sc (supAbs B.lo B.hi) * sc A.e := by
        rw [abs_mul]
        exact mul_le_mul' (abs_le_supAbs b1 b2) ae (abs_nonneg _) heA
      have tE : abs ((mant ya - Xa) * (mant yb - Xb)) ≤ sc A.e * sc B.e := by
        rw [abs_mul]
        exact mul_le_mul' ae be (abs_nonneg _) heB
      have total : abs (mant (ya * yb / 65536) - Xa * Xb)
          ≤ ulp + (sc (supAbs A.lo A.hi) * sc B.e + sc (supAbs B.lo B.hi) * sc A.e + sc A.e * sc B.e) := by
        rw [hsplit]
        refine le_trans (abs_add _ _) (add_le_add_both hf ?_)
        refine le_trans (abs_add _ _) (add_le_add_both ?_ tE)
        exact le_trans (abs_add _ _) (add_le_add_both tA tB)
      have req : ulp + (sc (supAbs A.lo A.hi) * sc B.e + sc (supAbs B.lo B.hi) * sc A.e + sc A.e * sc B.e)
          = sc2 (mulReq A B) := by
        unfold mulReq
        rw [sc_mul, sc_mul, sc_mul, ulp_eq, sc2_add, sc2_add, sc2_add]
        mach_mpoly [sc2 (supAbs A.lo A.hi * B.e), sc2 (supAbs B.lo B.hi * A.e), sc2 (A.e * B.e), sc2 (Wd * P)]
      rw [req] at total
      rw [sc_eq_sc2 c]
      exact le_trans total (sc2_le hreq)
  · cases h

theorem guardFmt_some {o : Option Enc} {N : Enc} (h : guardFmt o = some N) : o = some N ∧ inFmt N = true := by
  unfold guardFmt at h
  split at h
  · split at h
    · cases h
      exact ⟨rfl, by assumption⟩
    · cases h
  · cases h

/-- A node whose computed range is inside Q8.16 has a Q8.16 word. -/
theorem inQ_of_holds {N : Enc} {X : Real} {y : Int} (h : Holds N X y) (hf : inFmt N = true) : InQ y := by
  simp only [inFmt, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨h1, h2, he⟩ := h
  have up : mant y - X ≤ sc N.e := le_trans (le_abs_self _) he
  have dn : -(mant y - X) ≤ sc N.e := le_trans (neg_le_abs _) he
  constructor
  · -- the word's value is at least `X - e ≥ lo - e ≥ -2^23 · 2^-16`
    apply le_of_mant_le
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
    rw [mant_sc (-8388608)]
    exact le_trans (sc_le hf.1) (le_trans k1 k)
  · -- and at most `X + e ≤ hi + e ≤ (2^23 - 1) · 2^-16`
    apply le_of_mant_le
    have k : mant y ≤ X + sc N.e := by
      have := add_le_add_both up (le_refl X)
      have e1 : mant y - X + X = mant y := by mach_mpoly [mant y, X]
      have e2 : sc N.e + X = X + sc N.e := by mach_mpoly [X, sc N.e]
      rwa [e1, e2] at this
    have k1 : X + sc N.e ≤ sc (N.hi + N.e) := by
      rw [sc_add]
      exact add_le_add_both h2 (le_refl _)
    rw [mant_sc 8388607]
    exact le_trans k (le_trans k1 (sc_le hf.2))

/-- **The checker is sound, given the `div` and `exp` rules' soundness.** At every input word of the piece's box,
for any modules meeting the piece's two contracts, every node checked holds: its exact value is in its enclosure,
its word within its claim of it, and no word leaves Q8.16. -/
theorem chk_sound (hd : DivSound) (he : ExpSound) (p : Piece) {E R : Int → Int}
    (hE : ExpMeets E p.expC) (hR : RecMeets R p.recC) {x : Nat → Int} (hx : InBox p.box x) :
    ∀ (t : CTree) (N : Enc), chk p t = some N →
      Holds N (exact x t) (word E R x t) ∧ NoOverflow E R x t := by
  intro t
  induction t with
  | var i c =>
      intro N h
      cases hb : boxGet p.box i with
      | none => simp [chk, hb] at h
      | some b =>
          simp only [chk, hb] at h
          obtain ⟨hs, hf⟩ := guardFmt_some h
          have hb' := hx i b hb
          have H := varStep_sound hb'.1 hb'.2 hs
          exact ⟨H, inQ_of_holds H hf⟩
  | neg a c iha =>
      intro N h
      cases ha : chk p a with
      | none => simp [chk, ha] at h
      | some A =>
          simp only [chk, ha] at h
          obtain ⟨hs, hf⟩ := guardFmt_some h
          obtain ⟨HA, NA⟩ := iha A ha
          have H := negStep_sound HA hs
          exact ⟨H, NA, inQ_of_holds H hf⟩
  | mul a b c iha ihb =>
      intro N h
      cases ha : chk p a with
      | none => simp [chk, ha] at h
      | some A =>
          cases hb : chk p b with
          | none => simp [chk, ha, hb] at h
          | some B =>
              simp only [chk, ha, hb] at h
              obtain ⟨hs, hf⟩ := guardFmt_some h
              obtain ⟨HA, NA⟩ := iha A ha
              obtain ⟨HB, NB⟩ := ihb B hb
              have H := mulStep_sound HA HB hs
              exact ⟨H, NA, NB, inQ_of_holds H hf⟩
  | div a b c iha ihb =>
      intro N h
      cases ha : chk p a with
      | none => simp [chk, ha] at h
      | some A =>
          cases hb : chk p b with
          | none => simp [chk, ha, hb] at h
          | some B =>
              simp only [chk, ha, hb] at h
              obtain ⟨hs, hf⟩ := guardFmt_some h
              obtain ⟨HA, NA⟩ := iha A ha
              obtain ⟨HB, NB⟩ := ihb B hb
              have H := hd R p.recC A B N c (exact x a) (exact x b) (word E R x a) (word E R x b) hR HA HB hs
              exact ⟨H, NA, NB, inQ_of_holds H hf⟩
  | exp a c iha =>
      intro N h
      cases ha : chk p a with
      | none => simp [chk, ha] at h
      | some A =>
          simp only [chk, ha] at h
          obtain ⟨hs, hf⟩ := guardFmt_some h
          obtain ⟨HA, NA⟩ := iha A ha
          have H := he E p.expC A N c (exact x a) (word E R x a) hE HA hs
          exact ⟨H, NA, inQ_of_holds H hf⟩

/-- **A checked piece is a bound.** If `checkPiece p bound` returns `true`, then at every input word of the box and
for any modules meeting the piece's contracts, Forge's model is within `bound` (scale `2^-1088`) of the exact value,
and no node's word leaves Q8.16 -- given the `div` and `exp` rules' soundness (G3). -/
theorem checkPiece_sound (hd : DivSound) (he : ExpSound) {p : Piece} {bound : Int}
    (h : checkPiece p bound = true) {E R : Int → Int} (hE : ExpMeets E p.expC) (hR : RecMeets R p.recC)
    {x : Nat → Int} (hx : InBox p.box x) :
    abs (mant (word E R x p.tree) - exact x p.tree) ≤ sc bound ∧ NoOverflow E R x p.tree := by
  cases hN : chk p p.tree with
  | none => simp [checkPiece, hN] at h
  | some N =>
      simp only [checkPiece, hN, decide_eq_true_eq] at h
      obtain ⟨H, NO⟩ := chk_sound hd he p hE hR hx p.tree N hN
      exact ⟨le_trans H.2.2 (sc_le h), NO⟩

end CertCheck
end Real
end MachLib
