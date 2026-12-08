import MachLib.CertCheck.Corpus

/-!
# Module-free certificates of Forge's corpus, over Lean's rationals (Forge's RULINGS LC8, Route Q)

`CertCheck.Corpus` proves its checker sound over MachLib's reals, so a corpus theorem rests on `MachLib.Real` and 28
of its field and order axioms beside Lean's three. Nothing in these kernels needs a real number: the inputs are words
(integers over `2^16`), the constants are the rationals `n / d` their sources' decimals denote, and the operations are
`+`, `-`, negation and `*`. Every exact value is a rational. This file proves the SAME checker sound over Lean core's
`Rat`, so a corpus theorem rests on Lean's three axioms only (`propext`, `Classical.choice`, `Quot.sound`).

**What is reused, unchanged.** The computation (`KTree`, its word semantics `kword`, `shape`), the checker
(`kchk`, `kcheckPiece`, `allKCheck`, `kcovers`, every `*Step`), the overflow statement (`KNoOverflow`) and the cover's
soundness (`kcovers_sound`) are integer-only; an instance's decided facts are the same `Bool` facts. **What is new**:
the numbers' values over `Rat` (`scQ`, `sc2Q`, `mantQ`), the exact value over `Rat` (`kexactQ`), each step's soundness
again, and `kcertificate_sound_q`.

**The statement** is `kcertificate_sound`'s with `Rat` for MachLib's reals: at every input word of the box, the model's
word over `2^16` is within `B / 2^1088` of the exact value, and no node's word leaves `[wlo, whi]`.

**Proof style.** Linear and ring steps by core's `grind`; a product's sign by `Rat.mul_nonneg` on factors whose signs
are known, then `grind` (it does not reason about the sign of a product itself). **No axiom is added; no
`native_decide`.**
-/

namespace MachLib
namespace Real
namespace CertCheck

/-! ## Numbers over `Rat` -/

/-- The value of a number `n` at scale `2^-1088` (`scQ_eq`). -/
def scQ (n : Int) : Rat := (n : Rat) / (P : Rat)

/-- The value of a product of two numbers, at scale `2^-2176`. -/
def sc2Q (n : Int) : Rat := (n : Rat) / ((P : Rat) * (P : Rat))

/-- The value of a word: `w / 2^16`. -/
def mantQ (w : Int) : Rat := (w : Rat) / 65536

theorem P_eq_two_pow : ((P : Int) : Rat) = (2 : Rat) ^ 1088 := by decide +kernel

theorem scQ_eq (n : Int) : scQ n = (n : Rat) / (2 : Rat) ^ 1088 := by
  unfold scQ
  rw [P_eq_two_pow]

theorem PQ_pos : (0 : Rat) < (P : Rat) := Rat.intCast_pos.mpr P_pos

theorem PQ_ne : (P : Rat) ≠ 0 := Rat.ne_of_gt PQ_pos

private theorem P_eq_Wd : P = Wd * 65536 := by decide +kernel

theorem intCast_mono {a b : Int} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := Rat.intCast_le_intCast.mpr h

private theorem div_mono {a b p : Rat} (hp : 0 < p) (h : a ≤ b) : a / p ≤ b / p := by
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hp))

theorem scQ_le {a b : Int} (h : a ≤ b) : scQ a ≤ scQ b := div_mono PQ_pos (intCast_mono h)

theorem sc2Q_le {a b : Int} (h : a ≤ b) : sc2Q a ≤ sc2Q b :=
  div_mono (Rat.mul_pos PQ_pos PQ_pos) (intCast_mono h)

theorem scQ_zero : scQ 0 = 0 := by
  unfold scQ
  grind

theorem scQ_nonneg {a : Int} (h : 0 ≤ a) : 0 ≤ scQ a := by
  have k := scQ_le h
  rwa [scQ_zero] at k

theorem scQ_nonpos {a : Int} (h : a ≤ 0) : scQ a ≤ 0 := by
  have k := scQ_le h
  rwa [scQ_zero] at k

theorem scQ_add (a b : Int) : scQ (a + b) = scQ a + scQ b := by
  unfold scQ
  rw [Rat.intCast_add]
  grind

theorem scQ_neg (a : Int) : scQ (-a) = -scQ a := by
  unfold scQ
  rw [Rat.intCast_neg]
  grind

theorem scQ_sub (a b : Int) : scQ (a - b) = scQ a - scQ b := by
  unfold scQ
  rw [Rat.intCast_sub]
  grind

theorem sc2Q_add (a b : Int) : sc2Q (a + b) = sc2Q a + sc2Q b := by
  unfold sc2Q
  rw [Rat.intCast_add]
  grind

theorem scQ_mul (a b : Int) : scQ a * scQ b = sc2Q (a * b) := by
  unfold scQ sc2Q
  rw [Rat.intCast_mul]
  have := PQ_ne
  grind

/-- A number is its product with `P`, one scale down. -/
theorem scQ_eq_sc2Q (a : Int) : scQ a = sc2Q (a * P) := by
  unfold scQ sc2Q
  rw [Rat.intCast_mul]
  have := PQ_ne
  grind

/-- A word's value is the number `w · Wd`. -/
theorem mantQ_sc (w : Int) : mantQ w = scQ (w * Wd) := by
  unfold mantQ scQ
  have e : (P : Rat) = (Wd : Rat) * 65536 := by
    rw [P_eq_Wd, Rat.intCast_mul]
    rfl
  have hW : (Wd : Rat) ≠ 0 := Rat.ne_of_gt (Rat.intCast_pos.mpr Wd_pos)
  rw [e, Rat.intCast_mul]
  grind

/-- One `ulp` (`2^-16`, the floored multiply's error) at scale `2^-2176`. -/
theorem ulpQ_eq : mantQ 1 = sc2Q (Wd * P) := by
  rw [mantQ_sc, Int.one_mul, scQ_eq_sc2Q]

theorem mantQ_add (a b : Int) : mantQ (a + b) = mantQ a + mantQ b := by
  unfold mantQ
  rw [Rat.intCast_add]
  grind

theorem mantQ_sub (a b : Int) : mantQ (a - b) = mantQ a - mantQ b := by
  unfold mantQ
  rw [Rat.intCast_sub]
  grind

theorem mantQ_neg (a : Int) : mantQ (-a) = -mantQ a := by
  unfold mantQ
  rw [Rat.intCast_neg]
  grind

/-- Words are ordered as their values. -/
theorem le_of_mantQ_le {a b : Int} (h : mantQ a ≤ mantQ b) : a ≤ b := by
  unfold mantQ at h
  have k : (a : Rat) ≤ (b : Rat) := by grind
  exact Rat.intCast_le_intCast.mp k

/-! ## Rounding to the scale -/

theorem scQ_fdiv_le (m : Int) : scQ (fdiv m) ≤ sc2Q m := by
  rw [scQ_eq_sc2Q]
  apply sc2Q_le
  have := mul_ediv_le m P P_pos
  unfold fdiv
  rw [Int.mul_comm]
  exact this

theorem le_scQ_cdiv (m : Int) : sc2Q m ≤ scQ (cdiv m) := by
  rw [scQ_eq_sc2Q]
  apply sc2Q_le
  have := mul_ediv_le (-m) P P_pos
  unfold cdiv
  rw [Int.neg_mul, Int.mul_comm]
  omega

/-- The floored multiply is within one `ulp` below the exact product of the words' values. -/
theorem mantQ_floor_residue (ya yb : Int) :
    mantQ (ya * yb / 65536) ≤ mantQ ya * mantQ yb ∧ mantQ ya * mantQ yb - mantQ (ya * yb / 65536) ≤ mantQ 1 := by
  have h1 : 65536 * (ya * yb / 65536) ≤ ya * yb := Int.mul_ediv_self_le (by decide)
  have h2 : ya * yb < 65536 * (ya * yb / 65536) + 65536 := Int.lt_mul_ediv_self_add (by decide)
  have r1 : (65536 : Rat) * ((ya * yb / 65536 : Int) : Rat) ≤ (ya : Rat) * (yb : Rat) := by
    have := intCast_mono h1
    rwa [Rat.intCast_mul, Rat.intCast_mul] at this
  have r2 : (ya : Rat) * (yb : Rat) ≤ (65536 : Rat) * ((ya * yb / 65536 : Int) : Rat) + 65536 := by
    have := intCast_mono (Int.le_of_lt h2)
    rwa [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul] at this
  unfold mantQ
  constructor <;> grind

/-! ## Products of enclosed numbers -/

/-- A product's bound from its factors' two-sided bounds: `|X| ≤ M`, `|d| ≤ e` give `|X d| ≤ M e`. -/
theorem prod_bound {X M d e : Rat} (h1 : -M ≤ X) (h2 : X ≤ M) (h3 : -e ≤ d) (h4 : d ≤ e) :
    -(M * e) ≤ X * d ∧ X * d ≤ M * e := by
  have p1 := Rat.mul_nonneg (show 0 ≤ M - X by grind) (show 0 ≤ e - d by grind)
  have p2 := Rat.mul_nonneg (show 0 ≤ M + X by grind) (show 0 ≤ e + d by grind)
  have p3 := Rat.mul_nonneg (show 0 ≤ M - X by grind) (show 0 ≤ e + d by grind)
  have p4 := Rat.mul_nonneg (show 0 ≤ M + X by grind) (show 0 ≤ e - d by grind)
  constructor <;> grind

/-- `|X| ≤ max (|lo|, |hi|)` on `[lo, hi]`, two-sided. -/
theorem abs_le_supAbsQ {X : Rat} {lo hi : Int} (h1 : scQ lo ≤ X) (h2 : X ≤ scQ hi) :
    -scQ (supAbs lo hi) ≤ X ∧ X ≤ scQ (supAbs lo hi) := by
  have a := scQ_le (hi_le_supAbs lo hi)
  have b := scQ_le (neg_lo_le_supAbs lo hi)
  rw [scQ_neg] at b
  constructor <;> grind

/-- A product of two enclosed rationals is above any lower bound of the four corner products. -/
theorem mul_ge_of_cornersQ {x y : Rat} {a1 a2 b1 b2 L : Int}
    (hx1 : scQ a1 ≤ x) (hx2 : x ≤ scQ a2) (hy1 : scQ b1 ≤ y) (hy2 : y ≤ scQ b2)
    (c11 : L ≤ a1 * b1) (c12 : L ≤ a1 * b2) (c21 : L ≤ a2 * b1) (c22 : L ≤ a2 * b2) :
    sc2Q L ≤ x * y := by
  rcases (Rat.le_total : (0 : Rat) ≤ y ∨ y ≤ 0) with hy | hy
  · have f := Rat.mul_nonneg (show 0 ≤ x - scQ a1 by grind) hy
    rcases Int.le_total 0 a1 with ha | ha
    · have g := Rat.mul_nonneg (scQ_nonneg ha) (show 0 ≤ y - scQ b1 by grind)
      have e := scQ_mul a1 b1
      have m := sc2Q_le c11
      grind
    · have g := Rat.mul_nonneg (show 0 ≤ -scQ a1 by have := scQ_nonpos ha; grind)
        (show 0 ≤ scQ b2 - y by grind)
      have e := scQ_mul a1 b2
      have m := sc2Q_le c12
      grind
  · have f := Rat.mul_nonneg (show 0 ≤ scQ a2 - x by grind) (show 0 ≤ -y by grind)
    rcases Int.le_total 0 a2 with ha | ha
    · have g := Rat.mul_nonneg (scQ_nonneg ha) (show 0 ≤ y - scQ b1 by grind)
      have e := scQ_mul a2 b1
      have m := sc2Q_le c21
      grind
    · have g := Rat.mul_nonneg (show 0 ≤ -scQ a2 by have := scQ_nonpos ha; grind)
        (show 0 ≤ scQ b2 - y by grind)
      have e := scQ_mul a2 b2
      have m := sc2Q_le c22
      grind

/-- A product of two enclosed rationals is below any upper bound of the four corner products. -/
theorem mul_le_of_cornersQ {x y : Rat} {a1 a2 b1 b2 U : Int}
    (hx1 : scQ a1 ≤ x) (hx2 : x ≤ scQ a2) (hy1 : scQ b1 ≤ y) (hy2 : y ≤ scQ b2)
    (c11 : a1 * b1 ≤ U) (c12 : a1 * b2 ≤ U) (c21 : a2 * b1 ≤ U) (c22 : a2 * b2 ≤ U) :
    x * y ≤ sc2Q U := by
  rcases (Rat.le_total : (0 : Rat) ≤ y ∨ y ≤ 0) with hy | hy
  · have f := Rat.mul_nonneg (show 0 ≤ scQ a2 - x by grind) hy
    rcases Int.le_total 0 a2 with ha | ha
    · have g := Rat.mul_nonneg (scQ_nonneg ha) (show 0 ≤ scQ b2 - y by grind)
      have e := scQ_mul a2 b2
      have m := sc2Q_le c22
      grind
    · have g := Rat.mul_nonneg (show 0 ≤ -scQ a2 by have := scQ_nonpos ha; grind)
        (show 0 ≤ y - scQ b1 by grind)
      have e := scQ_mul a2 b1
      have m := sc2Q_le c21
      grind
  · have f := Rat.mul_nonneg (show 0 ≤ x - scQ a1 by grind) (show 0 ≤ -y by grind)
    rcases Int.le_total 0 a1 with ha | ha
    · have g := Rat.mul_nonneg (scQ_nonneg ha) (show 0 ≤ scQ b2 - y by grind)
      have e := scQ_mul a1 b2
      have m := sc2Q_le c12
      grind
    · have g := Rat.mul_nonneg (show 0 ≤ -scQ a1 by have := scQ_nonpos ha; grind)
        (show 0 ≤ y - scQ b1 by grind)
      have e := scQ_mul a1 b1
      have m := sc2Q_le c11
      grind

/-! ## The facts at a node, over `Rat` -/

/-- The node's facts at one input: its exact value `X` is in `[lo, hi]`, and its word `y` is within `e` of it (stated
two-sided; `Rat.abs` appears only in the final theorem). -/
def HoldsQ (N : Enc) (X : Rat) (y : Int) : Prop :=
  scQ N.lo ≤ X ∧ X ≤ scQ N.hi ∧ -scQ N.e ≤ mantQ y - X ∧ mantQ y - X ≤ scQ N.e

private theorem eQ_nonneg {N : Enc} {X : Rat} {y : Int} (h : HoldsQ N X y) : 0 ≤ scQ N.e := by
  obtain ⟨_, _, h3, h4⟩ := h
  grind

/-- The exact value over `Rat`, at the input words' values, each constant its true value `n / d`. -/
def kexactQ (x : Nat → Int) : KTree → Rat
  | .var i _ => mantQ (x i)
  | .const _ n d _ => (n : Rat) / (d : Rat)
  | .add a b _ => kexactQ x a + kexactQ x b
  | .sub a b _ => kexactQ x a - kexactQ x b
  | .neg a _ => -kexactQ x a
  | .mul a b _ => kexactQ x a * kexactQ x b
  | .sq a _ => kexactQ x a * kexactQ x a

theorem kexactQ_shape (x : Nat → Int) : ∀ t : KTree, kexactQ x (shape t) = kexactQ x t
  | .var _ _ => rfl
  | .const _ _ _ _ => rfl
  | .add a b _ => by simp only [shape, kexactQ, kexactQ_shape x a, kexactQ_shape x b]
  | .sub a b _ => by simp only [shape, kexactQ, kexactQ_shape x a, kexactQ_shape x b]
  | .neg a _ => by simp only [shape, kexactQ, kexactQ_shape x a]
  | .mul a b _ => by simp only [shape, kexactQ, kexactQ_shape x a, kexactQ_shape x b]
  | .sq a _ => by simp only [shape, kexactQ, kexactQ_shape x a]

/-! ## The rules, sound over `Rat` -/

theorem varStepQ_sound {b : Int × Int} {c : Int} {N : Enc} {w : Int} (h1 : b.1 ≤ w) (h2 : w ≤ b.2)
    (h : varStep b c = some N) : HoldsQ N (mantQ w) w := by
  unfold varStep at h
  split at h
  · rename_i hc
    cases h
    have z := scQ_nonneg hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · show scQ (b.1 * Wd) ≤ mantQ w
      rw [mantQ_sc]
      exact scQ_le (Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt Wd_pos))
    · show mantQ w ≤ scQ (b.2 * Wd)
      rw [mantQ_sc]
      exact scQ_le (Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt Wd_pos))
    · show -scQ c ≤ mantQ w - mantQ w
      grind
    · show mantQ w - mantQ w ≤ scQ c
      grind
  · cases h

theorem negStepQ_sound {A N : Enc} {c : Int} {Xa : Rat} {ya : Int} (hA : HoldsQ A Xa ya)
    (h : negStep A c = some N) : HoldsQ N (-Xa) (-ya) := by
  unfold negStep at h
  split at h
  · rename_i hc
    cases h
    obtain ⟨a1, a2, a3, a4⟩ := hA
    have m := scQ_le hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · show scQ (-A.hi) ≤ -Xa
      rw [scQ_neg]
      grind
    · show -Xa ≤ scQ (-A.lo)
      rw [scQ_neg]
      grind
    · show -scQ c ≤ mantQ (-ya) - -Xa
      rw [mantQ_neg]
      grind
    · show mantQ (-ya) - -Xa ≤ scQ c
      rw [mantQ_neg]
      grind
  · cases h

theorem mulStepQ_sound {A B N : Enc} {c : Int} {Xa Xb : Rat} {ya yb : Int}
    (hA : HoldsQ A Xa ya) (hB : HoldsQ B Xb yb) (h : mulStep A B c = some N) :
    HoldsQ N (Xa * Xb) (ya * yb / 65536) := by
  unfold mulStep at h
  split at h
  · rename_i hreq
    cases h
    have heA := eQ_nonneg hA
    have heB := eQ_nonneg hB
    obtain ⟨a1, a2, a3, a4⟩ := hA
    obtain ⟨b1, b2, b3, b4⟩ := hB
    refine ⟨?_, ?_, ?_⟩
    · show scQ (fdiv (cornerLo A B)) ≤ Xa * Xb
      refine Rat.le_trans (scQ_fdiv_le _) (mul_ge_of_cornersQ a1 a2 b1 b2 ?_ ?_ ?_ ?_) <;> unfold cornerLo
      · exact Int.le_trans (imin_le_left _ _) (imin_le_left _ _)
      · exact Int.le_trans (imin_le_left _ _) (imin_le_right _ _)
      · exact Int.le_trans (imin_le_right _ _) (imin_le_left _ _)
      · exact Int.le_trans (imin_le_right _ _) (imin_le_right _ _)
    · show Xa * Xb ≤ scQ (cdiv (cornerHi A B))
      refine Rat.le_trans (mul_le_of_cornersQ a1 a2 b1 b2 ?_ ?_ ?_ ?_) (le_scQ_cdiv _) <;> unfold cornerHi
      · exact Int.le_trans (le_imax_left _ _) (le_imax_left _ _)
      · exact Int.le_trans (le_imax_right _ _) (le_imax_left _ _)
      · exact Int.le_trans (le_imax_left _ _) (le_imax_right _ _)
      · exact Int.le_trans (le_imax_right _ _) (le_imax_right _ _)
    · -- the word's error: the floor's residue, then `Xa db + Xb da + da db`
      obtain ⟨f1, f2⟩ := mantQ_floor_residue ya yb
      obtain ⟨ma1, ma2⟩ := abs_le_supAbsQ a1 a2
      obtain ⟨mb1, mb2⟩ := abs_le_supAbsQ b1 b2
      obtain ⟨tA1, tA2⟩ := prod_bound ma1 ma2 (show -scQ B.e ≤ mantQ yb - Xb by grind) b4
      obtain ⟨tB1, tB2⟩ := prod_bound mb1 mb2 (show -scQ A.e ≤ mantQ ya - Xa by grind) a4
      obtain ⟨tE1, tE2⟩ := prod_bound (show -scQ A.e ≤ mantQ ya - Xa by grind) a4
        (show -scQ B.e ≤ mantQ yb - Xb by grind) b4
      have req : sc2Q (mulReq A B) = scQ (supAbs A.lo A.hi) * scQ B.e + scQ (supAbs B.lo B.hi) * scQ A.e
          + scQ A.e * scQ B.e + mantQ 1 := by
        unfold mulReq
        rw [sc2Q_add, sc2Q_add, sc2Q_add, scQ_mul, scQ_mul, scQ_mul, ulpQ_eq]
      have hc : sc2Q (mulReq A B) ≤ scQ c := by
        rw [scQ_eq_sc2Q c]
        exact sc2Q_le hreq
      constructor <;> grind
  · cases h

theorem constStepQ_sound {k n d c : Int} {N : Enc} (h : constStep k n d c = some N) :
    HoldsQ N ((n : Rat) / (d : Rat)) k := by
  unfold constStep at h
  split at h
  · rename_i hc
    obtain ⟨hd, he⟩ := hc
    cases h
    have hD : (0 : Rat) < (d : Rat) := Rat.intCast_pos.mpr hd
    have hDn : (d : Rat) ≠ 0 := Rat.ne_of_gt hD
    have hPn := PQ_ne
    have hDP : (0 : Rat) < (d : Rat) * (P : Rat) := Rat.mul_pos hD PQ_pos
    -- every bound is an integer inequality, cross-multiplied by `d · P`
    have eS : ∀ z : Int, scQ z * ((d : Rat) * (P : Rat)) = (z : Rat) * (d : Rat) := by
      intro z
      unfold scQ
      grind
    have eX : (n : Rat) / (d : Rat) * ((d : Rat) * (P : Rat)) = (n : Rat) * (P : Rat) := by grind
    have eM : mantQ k * ((d : Rat) * (P : Rat)) = ((k * Wd * d : Int) : Rat) := by
      rw [mantQ_sc, eS]
      simp only [Rat.intCast_mul]
    have eN : ((n : Rat) * (P : Rat)) = ((n * P : Int) : Rat) := by rw [Rat.intCast_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show scQ ((n * P) / d) ≤ (n : Rat) / (d : Rat)
      apply Rat.le_of_mul_le_mul_right _ hDP
      rw [eS, eX, eN, ← Rat.intCast_mul]
      apply intCast_mono
      rw [Int.mul_comm]
      exact mul_ediv_le (n * P) d hd
    · show (n : Rat) / (d : Rat) ≤ scQ (cdivBy (n * P) d)
      apply Rat.le_of_mul_le_mul_right _ hDP
      rw [eS, eX, eN, ← Rat.intCast_mul]
      apply intCast_mono
      have k0 := mul_ediv_le (-(n * P)) d hd
      unfold cdivBy
      rw [Int.neg_mul, Int.mul_comm (-(n * P) / d) d]
      omega
    · show -scQ c ≤ mantQ k - (n : Rat) / (d : Rat)
      apply Rat.le_of_mul_le_mul_right _ hDP
      have e1 : -scQ c * ((d : Rat) * (P : Rat)) = ((-(c * d) : Int) : Rat) := by
        have := eS c
        rw [Rat.intCast_neg, Rat.intCast_mul]
        grind
      have e2 : (mantQ k - (n : Rat) / (d : Rat)) * ((d : Rat) * (P : Rat))
          = ((k * Wd * d - n * P : Int) : Rat) := by
        rw [Rat.intCast_sub, ← eM, ← eN]
        grind
      rw [e1, e2]
      apply intCast_mono
      have := Int.le_trans (neg_le_iabs (k * Wd * d - n * P)) he
      omega
    · show mantQ k - (n : Rat) / (d : Rat) ≤ scQ c
      apply Rat.le_of_mul_le_mul_right _ hDP
      have e2 : (mantQ k - (n : Rat) / (d : Rat)) * ((d : Rat) * (P : Rat))
          = ((k * Wd * d - n * P : Int) : Rat) := by
        rw [Rat.intCast_sub, ← eM, ← eN]
        grind
      rw [e2, eS, ← Rat.intCast_mul]
      apply intCast_mono
      exact Int.le_trans (le_iabs (k * Wd * d - n * P)) he
  · cases h

theorem addStepQ_sound {A B N : Enc} {c : Int} {Xa Xb : Rat} {ya yb : Int}
    (hA : HoldsQ A Xa ya) (hB : HoldsQ B Xb yb) (h : addStep A B c = some N) :
    HoldsQ N (Xa + Xb) (ya + yb) := by
  unfold addStep at h
  split at h
  · rename_i hc
    cases h
    obtain ⟨a1, a2, a3, a4⟩ := hA
    obtain ⟨b1, b2, b3, b4⟩ := hB
    have m := scQ_le hc
    rw [scQ_add] at m
    refine ⟨?_, ?_, ?_, ?_⟩
    · show scQ (A.lo + B.lo) ≤ Xa + Xb
      rw [scQ_add]
      grind
    · show Xa + Xb ≤ scQ (A.hi + B.hi)
      rw [scQ_add]
      grind
    · show -scQ c ≤ mantQ (ya + yb) - (Xa + Xb)
      rw [mantQ_add]
      grind
    · show mantQ (ya + yb) - (Xa + Xb) ≤ scQ c
      rw [mantQ_add]
      grind
  · cases h

theorem subStepQ_sound {A B N : Enc} {c : Int} {Xa Xb : Rat} {ya yb : Int}
    (hA : HoldsQ A Xa ya) (hB : HoldsQ B Xb yb) (h : subStep A B c = some N) :
    HoldsQ N (Xa - Xb) (ya - yb) := by
  unfold subStep at h
  split at h
  · rename_i hc
    cases h
    obtain ⟨a1, a2, a3, a4⟩ := hA
    obtain ⟨b1, b2, b3, b4⟩ := hB
    have m := scQ_le hc
    rw [scQ_add] at m
    refine ⟨?_, ?_, ?_, ?_⟩
    · show scQ (A.lo - B.hi) ≤ Xa - Xb
      rw [scQ_sub]
      grind
    · show Xa - Xb ≤ scQ (A.hi - B.lo)
      rw [scQ_sub]
      grind
    · show -scQ c ≤ mantQ (ya - yb) - (Xa - Xb)
      rw [mantQ_sub]
      grind
    · show mantQ (ya - yb) - (Xa - Xb) ≤ scQ c
      rw [mantQ_sub]
      grind
  · cases h

theorem sqStepQ_sound {A N : Enc} {c : Int} {Xa : Rat} {ya : Int}
    (hA : HoldsQ A Xa ya) (h : sqStep A c = some N) : HoldsQ N (Xa * Xa) (ya * ya / 65536) := by
  unfold sqStep at h
  split at h
  · rename_i hreq
    cases h
    have hM : mulStep A A c = some ⟨fdiv (cornerLo A A), cdiv (cornerHi A A), c⟩ := by
      unfold mulStep
      rw [if_pos hreq]
    have H := mulStepQ_sound hA hA hM
    obtain ⟨a1, a2, _, _⟩ := hA
    refine ⟨?_, ?_, H.2.2⟩
    · show scQ (sqrLo A) ≤ Xa * Xa
      unfold sqrLo
      split
      · rename_i h0
        have s0 := scQ_nonneg h0
        have p := Rat.mul_nonneg (show 0 ≤ Xa - scQ A.lo by grind) (show 0 ≤ Xa + scQ A.lo by grind)
        have e := scQ_mul A.lo A.lo
        refine Rat.le_trans (scQ_fdiv_le _) ?_
        grind
      · split
        · rename_i _ h1
          have s1 := scQ_nonpos h1
          have p := Rat.mul_nonneg (show 0 ≤ scQ A.hi - Xa by grind) (show 0 ≤ -Xa - scQ A.hi by grind)
          have e := scQ_mul A.hi A.hi
          refine Rat.le_trans (scQ_fdiv_le _) ?_
          grind
        · rw [scQ_zero]
          rcases (Rat.le_total : (0 : Rat) ≤ Xa ∨ Xa ≤ 0) with hx | hx
          · exact Rat.mul_nonneg hx hx
          · have p := Rat.mul_nonneg (show 0 ≤ -Xa by grind) (show 0 ≤ -Xa by grind)
            grind
    · show Xa * Xa ≤ scQ (cdiv (supAbs A.lo A.hi * supAbs A.lo A.hi))
      obtain ⟨m1, m2⟩ := abs_le_supAbsQ a1 a2
      have p := Rat.mul_nonneg (show 0 ≤ scQ (supAbs A.lo A.hi) - Xa by grind)
        (show 0 ≤ scQ (supAbs A.lo A.hi) + Xa by grind)
      have e := scQ_mul (supAbs A.lo A.hi) (supAbs A.lo A.hi)
      refine Rat.le_trans ?_ (le_scQ_cdiv _)
      grind
  · cases h

/-- A node whose computed range is inside `[wlo, whi]` has a word there. -/
theorem inRange_of_holdsQ {wlo whi : Int} {N : Enc} {X : Rat} {y : Int} (h : HoldsQ N X y)
    (hf : inRange wlo whi N = true) : InRange wlo whi y := by
  simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨h1, h2, h3, h4⟩ := h
  have l := scQ_le hf.1
  have u := scQ_le hf.2
  rw [scQ_sub] at l
  rw [scQ_add] at u
  constructor
  · apply le_of_mantQ_le
    rw [mantQ_sc wlo]
    grind
  · apply le_of_mantQ_le
    rw [mantQ_sc whi]
    grind

/-! ## Soundness over `Rat` -/

/-- **The checker is sound over `Rat`.** At every input word of the piece's box, every node checked holds. -/
theorem kchkQ_sound (p : KPiece) {x : Nat → Int} (hx : InBox p.box x) :
    ∀ (t : KTree) (N : Enc), kchk p t = some N →
      HoldsQ N (kexactQ x t) (kword x t) ∧ KNoOverflow p.wlo p.whi x t := by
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
          have H := varStepQ_sound hb'.1 hb'.2 hs
          exact ⟨H, inRange_of_holdsQ H hf⟩
  | const k n d c =>
      intro N h
      simp only [kchk] at h
      obtain ⟨hs, hf⟩ := guardR_some h
      have H := constStepQ_sound hs
      exact ⟨H, inRange_of_holdsQ H hf⟩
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
              have H := addStepQ_sound HA HB hs
              exact ⟨H, NA, NB, inRange_of_holdsQ H hf⟩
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
              have H := subStepQ_sound HA HB hs
              exact ⟨H, NA, NB, inRange_of_holdsQ H hf⟩
  | neg a c iha =>
      intro N h
      cases ha : kchk p a with
      | none => simp [kchk, ha] at h
      | some A =>
          simp only [kchk, ha] at h
          obtain ⟨hs, hf⟩ := guardR_some h
          obtain ⟨HA, NA⟩ := iha A ha
          have H := negStepQ_sound HA hs
          exact ⟨H, NA, inRange_of_holdsQ H hf⟩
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
              have H := mulStepQ_sound HA HB hs
              exact ⟨H, NA, NB, inRange_of_holdsQ H hf⟩
  | sq a c iha =>
      intro N h
      cases ha : kchk p a with
      | none => simp [kchk, ha] at h
      | some A =>
          simp only [kchk, ha] at h
          obtain ⟨hs, hf⟩ := guardR_some h
          obtain ⟨HA, NA⟩ := iha A ha
          have H := sqStepQ_sound HA hs
          exact ⟨H, NA, inRange_of_holdsQ H hf⟩

/-- `|a| ≤ b` from its two sides. -/
theorem rat_abs_le {a b : Rat} (h1 : -b ≤ a) (h2 : a ≤ b) : Rat.abs a ≤ b := by
  unfold Rat.abs
  split <;> grind

/-- **A checked piece is a bound, over `Rat`.** -/
theorem kcheckPieceQ_sound {p : KPiece} {bound : Int} (h : kcheckPiece p bound = true) {x : Nat → Int}
    (hx : InBox p.box x) :
    Rat.abs (mantQ (kword x p.tree) - kexactQ x p.tree) ≤ scQ bound ∧ KNoOverflow p.wlo p.whi x p.tree := by
  cases hN : kchk p p.tree with
  | none => simp [kcheckPiece, hN] at h
  | some N =>
      simp only [kcheckPiece, hN, decide_eq_true_eq] at h
      obtain ⟨⟨_, _, H3, H4⟩, NO⟩ := kchkQ_sound p hx p.tree N hN
      have m := scQ_le h
      exact ⟨rat_abs_le (by grind) (by grind), NO⟩

/-- **A certificate whose pieces check and cover the box is a bound over the whole box, over `Rat`.** At every input
word `x` of the box, Forge's fixed-point model of `T` (its word over `2^16`, `mantQ`) is within `B / 2^1088` (`scQ_eq`)
of `T`'s exact rational value, and no node's word leaves `[wlo, whi]`. The hypotheses are `kcertificate_sound`'s. -/
theorem kcertificate_sound_q {ts : List (KPiece × Int)} {s : Split} {box : List (Int × Int)} {T : KTree}
    {wlo whi B : Int} (hc : allKCheck ts T wlo whi B = true) (hv : kcovers ts s box = true)
    {x : Nat → Int} (hx : InBox box x) :
    Rat.abs (mantQ (kword x T) - kexactQ x T) ≤ scQ B ∧ KNoOverflow wlo whi x T := by
  obtain ⟨q, hq, hin⟩ := kcovers_sound ts s box x hv hx
  have h1 := (List.all_eq_true.mp hc) q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨⟨hck, hb⟩, hs⟩, hlo⟩, hhi⟩ := h1
  obtain ⟨H, NO⟩ := kcheckPieceQ_sound hck hin
  rw [← hs, kword_shape, kexactQ_shape, kNoOverflow_shape, ← hlo, ← hhi]
  exact ⟨Rat.le_trans H (scQ_le hb), NO⟩

end CertCheck
end Real
end MachLib
