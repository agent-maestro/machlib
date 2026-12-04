import MachLib.CertCheck.ExpBounds

/-!
# The `exp` and `div` rules are sound (Forge's LEAN_CHECKER_PLAN, G3)

`chk_sound` (`CertCheck.Core`) took the soundness of these two rules as the hypotheses `ExpSound` and `DivSound`.
Here they are theorems, `expSound` and `divSound`.

* **`exp`.** The argument's word is one the exp module's contract covers (`fedIn`), so the module is within the
  contract's bound of `exp` at that word; and `|exp u - exp v| ≤ exp M · |u - v|` for `u, v ≤ M` (the tangent line),
  with `M = a_hi + e_a` bounded above by G2's `expHi`.
* **`div`.** The divisor is positive; `1 / X_b` lies in the reciprocal enclosure (`recEnc`); the reciprocal module is
  within its bound of `1 / m` at the divisor's word `m`, and `|1/m - 1/X_b| ≤ e_b / (m X_b)`; then the floored
  multiply as in `mul`. The checker's condition is this, cleared of denominators; it is mapped back exactly.
-/

namespace MachLib
namespace Real
namespace CertCheck

open FxSym (pow16 ulpp)

/-! ## Order and value lemmas -/

theorem sc_one : sc 1 = ulpp 68 := by
  unfold sc
  rw [ic_one, one_mul_thm]

theorem sc_lt {a b : Int} (h : a < b) : sc a < sc b := by
  have k := sc_le (show a + 1 ≤ b by omega)
  rw [sc_add, sc_one] at k
  have k2 : sc a < sc a + ulpp 68 := by
    have := add_lt_add_left (ulpp_pos 68) (sc a)
    rwa [add_zero] at this
  exact lt_of_lt_of_le k2 k

theorem int_lt_of_sc_lt {a b : Int} (h : sc a < sc b) : a < b := by
  rcases Int.lt_or_le a b with hab | hba
  · exact hab
  · exact absurd (lt_of_lt_of_le h (sc_le hba)) (lt_irrefl_ax _)

theorem int_nonneg_of_sc {a : Int} (h : 0 ≤ sc a) : 0 ≤ a := by
  rcases Int.lt_or_le a 0 with hn | hp
  · have k := sc_lt hn
    rw [sc_zero] at k
    exact absurd (lt_of_lt_of_le k h) (lt_irrefl_ax _)
  · exact hp

theorem e_nonneg' {N : Enc} {X : Real} {y : Int} (h : Holds N X y) : 0 ≤ sc N.e :=
  le_trans (abs_nonneg _) h.2.2

/-- A node's word is within its claim of its enclosure. -/
theorem holds_word_bounds {N : Enc} {X : Real} {y : Int} (h : Holds N X y) :
    sc (N.lo - N.e) ≤ mant y ∧ mant y ≤ sc (N.hi + N.e) := by
  obtain ⟨h1, h2, he⟩ := h
  have up : mant y - X ≤ sc N.e := le_trans (le_abs_self _) he
  have dn : -(mant y - X) ≤ sc N.e := le_trans (neg_le_abs _) he
  constructor
  · have k : X - sc N.e ≤ mant y := by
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
    exact le_trans k1 k
  · have k : mant y ≤ X + sc N.e := by
      have := add_le_add_both up (le_refl X)
      have e1 : mant y - X + X = mant y := by mach_mpoly [mant y, X]
      have e2 : sc N.e + X = X + sc N.e := by mach_mpoly [X, sc N.e]
      rwa [e1, e2] at this
    have k1 : X + sc N.e ≤ sc (N.hi + N.e) := by
      rw [sc_add]
      exact add_le_add_both h2 (le_refl _)
    exact le_trans k k1

/-- A node that `fedIn` admits has its word among the contract's words. -/
theorem word_in_contract {C : Contract} {N : Enc} {X : Real} {y : Int} (h : Holds N X y)
    (hf : fedIn C N.lo N.hi N.e = true) : C.wlo ≤ y ∧ y ≤ C.whi := by
  simp only [fedIn, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨b1, b2⟩ := holds_word_bounds h
  constructor
  · have k : mant (C.wlo - 1) < mant y := by
      rw [mant_sc]
      exact lt_of_lt_of_le (sc_lt hf.1) b1
    have k2 : C.wlo - 1 < y := by
      rcases Int.lt_or_le (C.wlo - 1) y with hh | hh
      · exact hh
      · exact absurd (lt_of_lt_of_le k (mant_le hh)) (lt_irrefl_ax _)
    omega
  · have k : mant y < mant (C.whi + 1) := by
      rw [mant_sc (C.whi + 1)]
      exact lt_of_le_of_lt b2 (sc_lt hf.2)
    have k2 : y < C.whi + 1 := by
      rcases Int.lt_or_le y (C.whi + 1) with hh | hh
      · exact hh
      · exact absurd (lt_of_lt_of_le k (mant_le hh)) (lt_irrefl_ax _)
    omega

/-! ## `exp` -/

/-- `exp u - exp v ≤ exp M (u - v)` for `v ≤ u ≤ M`: `exp v = exp u · exp (v - u)` and `1 + (v - u) ≤ exp (v - u)`. -/
theorem exp_sub_le_of_le {u v M : Real} (hvu : v ≤ u) (huM : u ≤ M) :
    abs (exp u - exp v) ≤ exp M * abs (u - v) := by
  have hev : exp v = exp u * exp (v - u) := by
    rw [← exp_add]
    congr 1
    mach_mpoly [u, v]
  have t : 1 + (v - u) ≤ exp (v - u) := one_add_le_exp_of_mvt (v - u)
  have d0 : 0 ≤ u - v := by
    have := add_le_add_both hvu (le_refl (-v))
    rw [add_neg, ← sub_def] at this
    exact this
  have nn : 0 ≤ exp u - exp v := by
    have := add_le_add_both (exp_monotone hvu) (le_refl (-exp v))
    rw [add_neg, ← sub_def] at this
    exact this
  rw [abs_of_nonneg nn, abs_of_nonneg d0]
  -- exp u - exp v = exp u (1 - exp (v - u)) ≤ exp u (u - v) ≤ exp M (u - v)
  have k1 : 1 - exp (v - u) ≤ u - v := by
    -- from the tangent line: 1 - exp (v - u) ≤ 1 - (1 + (v - u)) = u - v
    have k := neg_le_neg t
    have k2 := add_le_add_both (le_refl (1 : Real)) k
    have e3 : (1 : Real) + -exp (v - u) = 1 - exp (v - u) := by mach_mpoly [exp (v - u)]
    have e4 : (1 : Real) + -(1 + (v - u)) = u - v := by mach_mpoly [u, v]
    rw [e3, e4] at k2
    exact k2
  have k2 : exp u * (1 - exp (v - u)) ≤ exp u * (u - v) :=
    mul_le_mul_of_nonneg_left k1 (le_of_lt (exp_pos u))
  have k3 : exp u * (u - v) ≤ exp M * (u - v) := mul_le_mul_of_nonneg_right (exp_monotone huM) d0
  have e : exp u - exp v = exp u * (1 - exp (v - u)) := by
    rw [hev]
    mach_mpoly [exp u, exp (v - u)]
  rw [e]
  exact le_trans k2 k3

/-- `|exp u - exp v| ≤ exp M |u - v|` for `u, v ≤ M`. -/
theorem exp_lipschitz {u v M : Real} (hu : u ≤ M) (hv : v ≤ M) : abs (exp u - exp v) ≤ exp M * abs (u - v) := by
  rcases lt_total v u with h | h | h
  · exact exp_sub_le_of_le (le_of_lt h) hu
  · rw [h, show exp u - exp u = (0 : Real) by mach_mpoly [exp u], show u - u = (0 : Real) by mach_mpoly [u],
      abs_zero, mul_zero]
    exact le_refl 0
  · have k := exp_sub_le_of_le (le_of_lt h) hv
    rw [show exp u - exp v = -(exp v - exp u) by mach_mpoly [exp u, exp v], abs_neg,
      show u - v = -(v - u) by mach_mpoly [u, v], abs_neg]
    exact k

/-- **The `exp` rule is sound.** -/
theorem expSound : ExpSound := by
  intro E C A N c Xa ya hE hA h
  cases h1 : expHi (A.hi + A.e) with
  | none => simp [expStep, h1] at h
  | some EH =>
      cases h2 : expHi A.hi with
      | none => simp [expStep, h1, h2] at h
      | some H =>
          simp only [expStep, h1, h2] at h
          split at h
          · rename_i hc
            obtain rfl := (Option.some.inj h).symm
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            obtain ⟨hfed, hreq⟩ := hc
            have heA := e_nonneg' hA
            obtain ⟨hw1, hw2⟩ := word_in_contract hA hfed
            obtain ⟨_, hb2⟩ := holds_word_bounds hA
            refine ⟨?_, ?_, ?_⟩
            · exact le_trans (expLo_le A.lo) (exp_monotone hA.1)
            · exact le_trans (exp_monotone hA.2.1) (le_expHi h2)
            · show abs (mant (E ya) - exp Xa) ≤ sc c
              have hM1 : mant ya ≤ sc (A.hi + A.e) := hb2
              have hM2 : Xa ≤ sc (A.hi + A.e) := by
                rw [sc_add]
                have := add_le_add_both hA.2.1 heA
                rwa [add_zero] at this
              have lip := exp_lipschitz hM1 hM2
              have t2 : abs (exp (mant ya) - exp Xa) ≤ sc EH * sc A.e :=
                le_trans lip (mul_le_mul' (le_expHi h1) hA.2.2 (le_of_lt (exp_pos _)) heA)
              have t1 := hE ya hw1 hw2
              have split : mant (E ya) - exp Xa = (mant (E ya) - exp (mant ya)) + (exp (mant ya) - exp Xa) := by
                mach_mpoly [mant (E ya), exp (mant ya), exp Xa]
              rw [split]
              refine le_trans (abs_add _ _) (le_trans (add_le_add_both t1 t2) ?_)
              rw [sc_mul, sc_eq_sc2 C.bound, sc_eq_sc2 c, ← sc2_add]
              exact sc2_le (by rw [Int.add_comm]; exact hreq)
          · cases h

/-! ## `div` -/

private theorem le_of_mul_le_mul_right'' {a b c : Real} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  have hi : c * (1 / c) = 1 := mul_inv c (ne_of_gt hc)
  have k := mul_le_mul_of_nonneg_right h (le_of_lt (one_div_pos_of_pos hc))
  rw [mul_assoc, mul_assoc, hi, mul_one_ax, mul_one_ax] at k
  exact k

/-- `1 / a ≤ 1 / b` for `a ≥ b > 0`. -/
theorem one_div_le_one_div {a b : Real} (hb : 0 < b) (h : b ≤ a) : 1 / a ≤ 1 / b := by
  have ha : 0 < a := lt_of_lt_of_le hb h
  have k : (1 / a) * b ≤ (1 / a) * a := mul_le_mul_of_nonneg_left h (le_of_lt (one_div_pos_of_pos ha))
  rw [mul_comm (1 / a) a, mul_inv a (ne_of_gt ha)] at k
  -- (1/a) b ≤ 1 = (1/b) b
  have e : (1 / b) * b = 1 := by rw [mul_comm]; exact mul_inv b (ne_of_gt hb)
  exact le_of_mul_le_mul_right'' (by rw [e]; exact k) hb

/-- `1 / (a b) = (1 / a) (1 / b)` for nonzero `a`, `b`. -/
theorem one_div_mul {a b : Real} (ha : 0 < a) (hb : 0 < b) : 1 / (a * b) = (1 / a) * (1 / b) := by
  have hab : 0 < a * b := mul_pos ha hb
  have i1 := mul_inv a (ne_of_gt ha)
  have i2 := mul_inv b (ne_of_gt hb)
  have i3 := mul_inv (a * b) (ne_of_gt hab)
  -- both are the inverse of a b
  calc 1 / (a * b) = 1 / (a * b) * ((a * (1 / a)) * (b * (1 / b))) := by rw [i1, i2, mul_one_ax, mul_one_ax]
    _ = ((a * b) * (1 / (a * b))) * ((1 / a) * (1 / b)) := by
        mach_mpoly [a, b, 1 / a, 1 / b, 1 / (a * b)]
    _ = (1 / a) * (1 / b) := by rw [i3, one_mul_thm]

/-- `|1/m - 1/X| ≤ e (1/m)(1/X)` when `|m - X| ≤ e`, `m, X > 0`. -/
theorem abs_inv_sub_le {m X e : Real} (hm : 0 < m) (hX : 0 < X) (h : abs (m - X) ≤ e) :
    abs (1 / m - 1 / X) ≤ e * ((1 / m) * (1 / X)) := by
  have im := mul_inv m (ne_of_gt hm)
  have iX := mul_inv X (ne_of_gt hX)
  have e1 : 1 / m - 1 / X = (X - m) * ((1 / m) * (1 / X)) := by
    calc 1 / m - 1 / X = (1 / m) * (X * (1 / X)) - (m * (1 / m)) * (1 / X) := by
          rw [im, iX, mul_one_ax, one_mul_thm]
      _ = (X - m) * ((1 / m) * (1 / X)) := by mach_mpoly [m, X, 1 / m, 1 / X]
  have pos : 0 ≤ (1 / m) * (1 / X) := mul_nonneg (le_of_lt (one_div_pos_of_pos hm)) (le_of_lt (one_div_pos_of_pos hX))
  rw [e1, abs_mul, abs_of_nonneg pos, show X - m = -(m - X) by mach_mpoly [m, X], abs_neg]
  exact mul_le_mul_of_nonneg_right h pos

/-- The reciprocal enclosure. -/
theorem recEnc_holds {B : Enc} {Xb : Real} (hlo : 0 < B.lo) (h1 : sc B.lo ≤ Xb) (h2 : Xb ≤ sc B.hi) :
    sc (recEnc B).lo ≤ 1 / Xb ∧ 1 / Xb ≤ sc (recEnc B).hi := by
  have hXb : 0 < Xb := lt_of_lt_of_le (by have := sc_lt hlo; rwa [sc_zero] at this) h1
  have hhi : 0 < B.hi := int_lt_of_sc_lt (by rw [sc_zero]; exact lt_of_lt_of_le hXb h2)
  have iX := mul_inv Xb (ne_of_gt hXb)
  have sP : sc P = 1 := FxSym.ic_pow16 68
  have one : sc2 (P * P) = 1 := by rw [← sc_mul, sP, one_mul_thm]
  constructor
  · -- r · Xb ≤ r · B.hi = sc2 (r B.hi) ≤ sc2 (P²) = 1
    show sc ((P * P) / B.hi) ≤ 1 / Xb
    have r0 : 0 ≤ (P * P) / B.hi := Int.ediv_nonneg (Int.le_of_lt (Int.mul_pos P_pos P_pos)) (Int.le_of_lt hhi)
    have k1 : sc ((P * P) / B.hi) * Xb ≤ sc ((P * P) / B.hi) * sc B.hi := mul_le_mul_of_nonneg_left h2 (sc_nonneg r0)
    have k2 : sc ((P * P) / B.hi) * sc B.hi ≤ 1 := by
      rw [sc_mul, ← one, Int.mul_comm]
      exact sc2_le (mul_ediv_le _ _ hhi)
    have k := le_trans k1 k2
    rw [← iX, mul_comm Xb] at k
    exact le_of_mul_le_mul_right'' k hXb
  · show 1 / Xb ≤ sc (cdivBy (P * P) B.lo)
    have hu := le_mul_cdivBy (P * P) B.lo hlo
    have u0 : 0 ≤ cdivBy (P * P) B.lo := by
      rcases Int.lt_or_le (cdivBy (P * P) B.lo) 0 with hn | hp
      · have m := Int.mul_le_mul_of_nonneg_left (show cdivBy (P * P) B.lo ≤ 0 by omega) (Int.le_of_lt hlo)
        have pp : 0 < P * P := Int.mul_pos P_pos P_pos
        omega
      · exact hp
    have k1 : 1 ≤ sc (cdivBy (P * P) B.lo) * sc B.lo := by
      rw [sc_mul, ← one]
      exact sc2_le (by rw [Int.mul_comm (cdivBy (P * P) B.lo) B.lo]; exact hu)
    have k2 : sc (cdivBy (P * P) B.lo) * sc B.lo ≤ sc (cdivBy (P * P) B.lo) * Xb :=
      mul_le_mul_of_nonneg_left h1 (sc_nonneg u0)
    have k := le_trans k1 k2
    rw [← iX, mul_comm Xb] at k
    exact le_of_mul_le_mul_right'' k hXb

/-- The checker's `div` condition, cleared of denominators, read back over the reals. With `D = (b_l - e_b) b_l`,
`e_r = e_R + e_b / D`: `ulp + |a| e_r + e_a / b_l + e_a e_r ≤ c`. -/
theorem div_req_real {A B : Enc} {C : Contract} {c : Int} (hpos : 0 < B.lo - B.e) (hBe : 0 ≤ B.e)
    (hreq : Wd * P * ((B.lo - B.e) * B.lo)
          + (supAbs A.lo A.hi + A.e) * (C.bound * ((B.lo - B.e) * B.lo) + B.e * (P * P))
          + A.e * (P * P) * (B.lo - B.e)
        ≤ c * P * ((B.lo - B.e) * B.lo)) :
    ulp + sc (supAbs A.lo A.hi) * (sc C.bound + sc B.e * (1 / (sc (B.lo - B.e) * sc B.lo)))
      + (1 / sc B.lo) * sc A.e + sc A.e * (sc C.bound + sc B.e * (1 / (sc (B.lo - B.e) * sc B.lo)))
      ≤ sc c := by
  have u0 : 0 ≤ ulpp 68 := le_of_lt (ulpp_pos 68)
  have hpu : ic P * ulpp 68 = 1 := FxSym.ic_pow16 68
  have hwu : ic Wd * ulpp 68 = ulp := by
    have := ulp_eq
    rw [← sc_eq_sc2] at this
    exact this.symm
  have l0 : 0 < sc (B.lo - B.e) := by have := sc_lt hpos; rwa [sc_zero] at this
  have b0 : 0 < sc B.lo := by have := sc_lt (show 0 < B.lo by omega); rwa [sc_zero] at this
  have D0 : 0 < sc (B.lo - B.e) * sc B.lo := mul_pos l0 b0
  -- the integer condition, times `u^4`
  have hI := mul_le_mul_of_nonneg_right (ic_le hreq) (mul_nonneg (mul_nonneg u0 u0) (mul_nonneg u0 u0))
  have eL : ic (Wd * P * ((B.lo - B.e) * B.lo)
          + (supAbs A.lo A.hi + A.e) * (C.bound * ((B.lo - B.e) * B.lo) + B.e * (P * P))
          + A.e * (P * P) * (B.lo - B.e)) * ((ulpp 68 * ulpp 68) * (ulpp 68 * ulpp 68))
      = (ic Wd * ulpp 68) * (ic P * ulpp 68) * ((ic (B.lo - B.e) * ulpp 68) * (ic B.lo * ulpp 68))
        + ((ic (supAbs A.lo A.hi) * ulpp 68) + (ic A.e * ulpp 68))
          * ((ic C.bound * ulpp 68) * ((ic (B.lo - B.e) * ulpp 68) * (ic B.lo * ulpp 68))
            + (ic B.e * ulpp 68) * ((ic P * ulpp 68) * (ic P * ulpp 68)))
        + (ic A.e * ulpp 68) * ((ic P * ulpp 68) * (ic P * ulpp 68)) * (ic (B.lo - B.e) * ulpp 68) := by
    simp only [ic_add, ic_mul]
    mach_mpoly [ic Wd, ic P, ic (B.lo - B.e), ic B.lo, ic (supAbs A.lo A.hi), ic A.e, ic C.bound, ic B.e, ulpp 68]
  have eR : ic (c * P * ((B.lo - B.e) * B.lo)) * ((ulpp 68 * ulpp 68) * (ulpp 68 * ulpp 68))
      = (ic c * ulpp 68) * (ic P * ulpp 68) * ((ic (B.lo - B.e) * ulpp 68) * (ic B.lo * ulpp 68)) := by
    simp only [ic_mul]
    mach_mpoly [ic c, ic P, ic (B.lo - B.e), ic B.lo, ulpp 68]
  rw [eL, eR, hpu, hwu] at hI
  -- in `sc` form: ulp D + (M + e_a)(e_R D + e_b) + e_a l ≤ c D, with D = l b
  have T : ulp * (sc (B.lo - B.e) * sc B.lo)
        + (sc (supAbs A.lo A.hi) + sc A.e) * (sc C.bound * (sc (B.lo - B.e) * sc B.lo) + sc B.e)
        + sc A.e * sc (B.lo - B.e)
      ≤ sc c * (sc (B.lo - B.e) * sc B.lo) := by
    have e1 : ulp * 1 * (sc (B.lo - B.e) * sc B.lo)
          + (sc (supAbs A.lo A.hi) + sc A.e) * (sc C.bound * (sc (B.lo - B.e) * sc B.lo) + sc B.e * (1 * 1))
          + sc A.e * (1 * 1) * sc (B.lo - B.e)
        = ulp * (sc (B.lo - B.e) * sc B.lo)
          + (sc (supAbs A.lo A.hi) + sc A.e) * (sc C.bound * (sc (B.lo - B.e) * sc B.lo) + sc B.e)
          + sc A.e * sc (B.lo - B.e) := by
      mach_mpoly [ulp, sc (B.lo - B.e), sc B.lo, sc (supAbs A.lo A.hi), sc A.e, sc C.bound, sc B.e]
    have e2 : sc c * 1 * (sc (B.lo - B.e) * sc B.lo) = sc c * (sc (B.lo - B.e) * sc B.lo) := by
      mach_mpoly [sc c, sc (B.lo - B.e), sc B.lo]
    rw [← e1, ← e2]
    exact hI
  -- the real expression times `D` is `T`'s left side
  have iD := mul_inv (sc (B.lo - B.e) * sc B.lo) (ne_of_gt D0)
  have ib := mul_inv (sc B.lo) (ne_of_gt b0)
  have alg : (ulp + sc (supAbs A.lo A.hi) * (sc C.bound + sc B.e * (1 / (sc (B.lo - B.e) * sc B.lo)))
        + (1 / sc B.lo) * sc A.e + sc A.e * (sc C.bound + sc B.e * (1 / (sc (B.lo - B.e) * sc B.lo))))
        * (sc (B.lo - B.e) * sc B.lo)
      = ulp * (sc (B.lo - B.e) * sc B.lo)
        + (sc (supAbs A.lo A.hi) + sc A.e)
          * (sc C.bound * (sc (B.lo - B.e) * sc B.lo)
            + sc B.e * ((sc (B.lo - B.e) * sc B.lo) * (1 / (sc (B.lo - B.e) * sc B.lo))))
        + sc A.e * sc (B.lo - B.e) * (sc B.lo * (1 / sc B.lo)) := by
    mach_mpoly [ulp, sc (supAbs A.lo A.hi), sc C.bound, sc B.e, 1 / (sc (B.lo - B.e) * sc B.lo), sc B.lo,
      1 / sc B.lo, sc A.e, sc (B.lo - B.e)]
  rw [iD, ib, mul_one_ax, mul_one_ax] at alg
  have k : (ulp + sc (supAbs A.lo A.hi) * (sc C.bound + sc B.e * (1 / (sc (B.lo - B.e) * sc B.lo)))
        + (1 / sc B.lo) * sc A.e + sc A.e * (sc C.bound + sc B.e * (1 / (sc (B.lo - B.e) * sc B.lo))))
        * (sc (B.lo - B.e) * sc B.lo) ≤ sc c * (sc (B.lo - B.e) * sc B.lo) := by
    rw [alg]
    exact T
  exact le_of_mul_le_mul_right'' k D0

/-- **The `div` rule is sound.** -/
theorem divSound : DivSound := by
  intro R C A B N c Xa Xb ya yb hR hA hB h
  unfold divStep at h
  split at h
  · rename_i hc
    obtain rfl := (Option.some.inj h).symm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hpos, hfed⟩, hreq⟩ := hc
    have heA := e_nonneg' hA
    have heB := e_nonneg' hB
    have hBe : 0 ≤ B.e := int_nonneg_of_sc heB
    have hlo : 0 < B.lo := by omega
    have b0 : 0 < sc B.lo := by have := sc_lt hlo; rwa [sc_zero] at this
    have hXb : 0 < Xb := lt_of_lt_of_le b0 hB.1
    have l0 : 0 < sc (B.lo - B.e) := by have := sc_lt hpos; rwa [sc_zero] at this
    obtain ⟨r1, r2⟩ := recEnc_holds hlo hB.1 hB.2.1
    obtain ⟨hw1, hw2⟩ := word_in_contract hB hfed
    have hm : sc (B.lo - B.e) ≤ mant yb := (holds_word_bounds hB).1
    have m0 : 0 < mant yb := lt_of_lt_of_le l0 hm
    rw [div_def Xa Xb (ne_of_gt hXb)]
    refine ⟨?_, ?_, ?_⟩
    · show sc (fdiv (cornerLo A (recEnc B))) ≤ Xa * (1 / Xb)
      refine le_trans (sc_fdiv_le _) (mul_ge_of_corners hA.1 hA.2.1 r1 r2 ?_ ?_ ?_ ?_) <;> unfold cornerLo
      · exact Int.le_trans (imin_le_left _ _) (imin_le_left _ _)
      · exact Int.le_trans (imin_le_left _ _) (imin_le_right _ _)
      · exact Int.le_trans (imin_le_right _ _) (imin_le_left _ _)
      · exact Int.le_trans (imin_le_right _ _) (imin_le_right _ _)
    · show Xa * (1 / Xb) ≤ sc (cdiv (cornerHi A (recEnc B)))
      refine le_trans (mul_le_of_corners hA.1 hA.2.1 r1 r2 ?_ ?_ ?_ ?_) (le_sc_cdiv _) <;> unfold cornerHi
      · exact Int.le_trans (le_imax_left _ _) (le_imax_left _ _)
      · exact Int.le_trans (le_imax_right _ _) (le_imax_left _ _)
      · exact Int.le_trans (le_imax_left _ _) (le_imax_right _ _)
      · exact Int.le_trans (le_imax_right _ _) (le_imax_right _ _)
    · show abs (mant (ya * R yb / 65536) - Xa * (1 / Xb)) ≤ sc c
      -- the reciprocal's error: the module, then the divisor's error through `1/x`
      have tR := hR yb hw1 hw2
      have cb0 : 0 ≤ sc C.bound := le_trans (abs_nonneg _) tR
      have tQ := abs_inv_sub_le m0 hXb hB.2.2
      have hq : (1 / mant yb) * (1 / Xb) ≤ 1 / (sc (B.lo - B.e) * sc B.lo) := by
        rw [← one_div_mul m0 hXb]
        exact one_div_le_one_div (mul_pos l0 b0)
          (mul_le_mul' hm hB.1 (le_of_lt l0) (le_of_lt hXb))
      have δ0 : 0 ≤ 1 / (sc (B.lo - B.e) * sc B.lo) := le_of_lt (one_div_pos_of_pos (mul_pos l0 b0))
      have er : abs (mant (R yb) - 1 / Xb)
          ≤ sc C.bound + sc B.e * (1 / (sc (B.lo - B.e) * sc B.lo)) := by
        have sp : mant (R yb) - 1 / Xb = (mant (R yb) - 1 / mant yb) + (1 / mant yb - 1 / Xb) := by
          mach_mpoly [mant (R yb), 1 / mant yb, 1 / Xb]
        rw [sp]
        exact le_trans (abs_add _ _)
          (add_le_add_both tR (le_trans tQ (mul_le_mul_of_nonneg_left hq heB)))
      have er0 : 0 ≤ sc C.bound + sc B.e * (1 / (sc (B.lo - B.e) * sc B.lo)) :=
        le_trans (abs_nonneg _) er
      have ρ0 : 0 ≤ 1 / Xb := le_of_lt (one_div_pos_of_pos hXb)
      have hρ : 1 / Xb ≤ 1 / sc B.lo := one_div_le_one_div b0 hB.1
      -- the floored multiply, and the product's error as in `mul`
      have hf := mant_floor_residue ya (R yb)
      have hsplit : mant (ya * R yb / 65536) - Xa * (1 / Xb)
          = (mant (ya * R yb / 65536) - mant ya * mant (R yb))
            + (Xa * (mant (R yb) - 1 / Xb) + (1 / Xb) * (mant ya - Xa)
              + (mant ya - Xa) * (mant (R yb) - 1 / Xb)) := by
        mach_mpoly [mant (ya * R yb / 65536), mant ya, mant (R yb), Xa, 1 / Xb]
      have tA : abs (Xa * (mant (R yb) - 1 / Xb))
          ≤ sc (supAbs A.lo A.hi) * (sc C.bound + sc B.e * (1 / (sc (B.lo - B.e) * sc B.lo))) := by
        rw [abs_mul]
        exact mul_le_mul' (abs_le_supAbs hA.1 hA.2.1) er (abs_nonneg _) er0
      have tB : abs ((1 / Xb) * (mant ya - Xa)) ≤ (1 / sc B.lo) * sc A.e := by
        rw [abs_mul, abs_of_nonneg ρ0]
        exact mul_le_mul' hρ hA.2.2 ρ0 heA
      have tE : abs ((mant ya - Xa) * (mant (R yb) - 1 / Xb))
          ≤ sc A.e * (sc C.bound + sc B.e * (1 / (sc (B.lo - B.e) * sc B.lo))) := by
        rw [abs_mul]
        exact mul_le_mul' hA.2.2 er (abs_nonneg _) er0
      have total : abs (mant (ya * R yb / 65536) - Xa * (1 / Xb))
          ≤ ulp + (sc (supAbs A.lo A.hi) * (sc C.bound + sc B.e * (1 / (sc (B.lo - B.e) * sc B.lo)))
            + (1 / sc B.lo) * sc A.e
            + sc A.e * (sc C.bound + sc B.e * (1 / (sc (B.lo - B.e) * sc B.lo)))) := by
        rw [hsplit]
        refine le_trans (abs_add _ _) (add_le_add_both hf ?_)
        refine le_trans (abs_add _ _) (add_le_add_both ?_ tE)
        exact le_trans (abs_add _ _) (add_le_add_both tA tB)
      refine le_trans total (le_trans (le_of_eq ?_) (div_req_real hpos hBe hreq))
      mach_mpoly [ulp, sc (supAbs A.lo A.hi), sc C.bound, sc B.e, 1 / (sc (B.lo - B.e) * sc B.lo),
        1 / sc B.lo, sc A.e]
  · cases h

/-! ## The checker, unconditionally -/

/-- **A checked piece is a bound**, now with no hypothesis on the rules: at every input word of the box, for any
exp and reciprocal modules meeting the piece's contracts, Forge's model is within `bound` of the exact value, and
no node's word leaves Q8.16. -/
theorem checkPiece_sound' {p : Piece} {bound : Int} (h : checkPiece p bound = true) {E R : Int → Int}
    (hE : ExpMeets E p.expC) (hR : RecMeets R p.recC) {x : Nat → Int} (hx : InBox p.box x) :
    abs (mant (word E R x p.tree) - exact x p.tree) ≤ sc bound ∧ NoOverflow E R x p.tree :=
  checkPiece_sound divSound expSound h hE hR hx

end CertCheck
end Real
end MachLib
