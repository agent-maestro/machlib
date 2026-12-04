import MachLib.CertCheck.Core
import MachLib.ExpTangentLine

/-!
# `exp`, bounded by computation (Forge's LEAN_CHECKER_PLAN, G2)

`expLo` and `expHi` (`CertCheck.Core`) are integer computations. Here they are proved to bound `exp`:
`sc (expLo z) ≤ exp (sc z)`, and `exp (sc z) ≤ sc h` whenever `expHi z = some h`.

**How.** `exp s = exp (s / 2^128) ^ (2^128)` (`exp_add`, 128 doublings). At `x = s / 2^128` the tangent line
`1 + x ≤ exp x` (`one_add_le_exp_of_mvt`) bounds `exp x` from below, and read at `-x` it bounds it from above,
`exp x ≤ 1 / (1 - x)` for `x < 1` (`exp x · exp (-x) = 1`). Squaring is monotone on nonnegative numbers, so each
floored (ceiled) square stays below (above) the true one, 128 times.

**What it rests on.** `exp_add`, `exp_pos`, `exp_zero` and the tangent line by the mean-value theorem
(`one_add_le_exp_of_mvt`: `mean_value_theorem_ct`, `HasDerivAt_exp`), not the axiom `one_add_le_exp`, which
Forge's axiom policy does not admit. No series, no new axiom.
-/

namespace MachLib
namespace Real
namespace CertCheck

open FxSym (pow16 ulpp)

/-- Square `k` times, over the reals. -/
noncomputable def sqIter : Nat → Real → Real
  | 0, v => v
  | k + 1, v => sqIter k (v * v)

private theorem natCast_one' : natCast 1 = (1 : Real) := by
  rw [show (1 : Nat) = 0 + 1 from rfl, natCast_succ, natCast_zero]
  exact zero_add 1

private theorem natCast_two' : natCast 2 = (1 : Real) + 1 := by
  rw [show (2 : Nat) = 1 + 1 from rfl, natCast_succ, natCast_one']

/-- `exp x` squared `k` times is `exp (x · 2^k)`. -/
theorem exp_sqIter : ∀ (k : Nat) (x : Real), sqIter k (exp x) = exp (x * natCast (2 ^ k))
  | 0, x => by
      show exp x = exp (x * natCast 1)
      rw [natCast_one', mul_one_ax]
  | k + 1, x => by
      show sqIter k (exp x * exp x) = exp (x * natCast (2 ^ (k + 1)))
      rw [← exp_add, exp_sqIter k (x + x), Nat.pow_succ, natCast_mul, natCast_two']
      congr 1
      mach_mpoly [x, natCast (2 ^ k)]

theorem ulpp_pos : ∀ k : Nat, 0 < ulpp k
  | 0 => zero_lt_one_ax
  | k + 1 => mul_pos ulp_pos (ulpp_pos k)

theorem Q_pos : 0 < Q := pow16_pos 8

private theorem ic_Q : ic Q = natCast (2 ^ 128) := by
  rw [show Q = ((2 ^ 128 : Nat) : Int) by decide +kernel]
  exact ic_ofNat _

private theorem icQ_ulpp8 : ic Q * ulpp 8 = 1 := FxSym.ic_pow16 8

private theorem sc_P : sc P = 1 := FxSym.ic_pow16 68

/-- `exp s = exp (s / 2^128)` squared 128 times. -/
theorem exp_eq_sqIter (z : Int) : exp (sc z) = sqIter 128 (exp (sc z * ulpp 8)) := by
  rw [exp_sqIter 128, ← ic_Q]
  congr 1
  rw [mul_assoc, mul_comm (ulpp 8), icQ_ulpp8, mul_one_ax]

/-- `z / Q` floored is at most `s / 2^128`. -/
theorem sc_div_Q_le (z : Int) : sc (z / Q) ≤ sc z * ulpp 8 := by
  have h := ic_le (mul_ediv_le z Q Q_pos)
  rw [ic_mul] at h
  have k := mul_le_mul_of_nonneg_right h (mul_nonneg (le_of_lt (ulpp_pos 8)) (le_of_lt (ulpp_pos 68)))
  have e1 : ic Q * ic (z / Q) * (ulpp 8 * ulpp 68) = ic (z / Q) * ulpp 68 * (ic Q * ulpp 8) := by
    mach_mpoly [ic Q, ic (z / Q), ulpp 8, ulpp 68]
  have e2 : ic z * (ulpp 8 * ulpp 68) = ic z * ulpp 68 * ulpp 8 := by
    mach_mpoly [ic z, ulpp 8, ulpp 68]
  rw [e1, e2, icQ_ulpp8, mul_one_ax] at k
  exact k

/-- `z / Q` ceiled is at least `s / 2^128`. -/
theorem le_sc_cdivBy_Q (z : Int) : sc z * ulpp 8 ≤ sc (cdivBy z Q) := by
  have h0 := mul_ediv_le (-z) Q Q_pos
  have h : z ≤ Q * cdivBy z Q := by
    unfold cdivBy
    rw [Int.mul_neg]
    omega
  have h1 := ic_le h
  rw [ic_mul] at h1
  have k := mul_le_mul_of_nonneg_right h1 (mul_nonneg (le_of_lt (ulpp_pos 8)) (le_of_lt (ulpp_pos 68)))
  have e1 : ic Q * ic (cdivBy z Q) * (ulpp 8 * ulpp 68) = ic (cdivBy z Q) * ulpp 68 * (ic Q * ulpp 8) := by
    mach_mpoly [ic Q, ic (cdivBy z Q), ulpp 8, ulpp 68]
  have e2 : ic z * (ulpp 8 * ulpp 68) = ic z * ulpp 68 * ulpp 8 := by
    mach_mpoly [ic z, ulpp 8, ulpp 68]
  rw [e1, e2, icQ_ulpp8, mul_one_ax] at k
  exact k

/-- Floored squares stay below the true ones. -/
theorem sqLo_le : ∀ (k : Nat) (b : Int) (v : Real), 0 ≤ b → sc b ≤ v → sc (sqLo k b) ≤ sqIter k v
  | 0, _, _, _, h => h
  | k + 1, b, v, hb, h => by
      show sc (sqLo k (b * b / P)) ≤ sqIter k (v * v)
      apply sqLo_le k
      · exact Int.ediv_nonneg (Int.mul_nonneg hb hb) (Int.le_of_lt P_pos)
      · have h0 : 0 ≤ sc b := sc_nonneg hb
        have k1 : sc (b * b / P) ≤ sc2 (b * b) := sc_fdiv_le (b * b)
        rw [← sc_mul] at k1
        exact le_trans k1 (mul_le_mul' h h h0 (le_trans h0 h))

/-- Ceiled squares stay above the true ones. -/
theorem sqHi_ge : ∀ (k : Nat) (u : Int) (v : Real), 0 ≤ v → v ≤ sc u → sqIter k v ≤ sc (sqHi k u)
  | 0, _, _, _, h => h
  | k + 1, u, v, hv, h => by
      show sqIter k (v * v) ≤ sc (sqHi k (cdivBy (u * u) P))
      apply sqHi_ge k
      · exact mul_nonneg hv hv
      · have k1 : sc2 (u * u) ≤ sc (cdivBy (u * u) P) := le_sc_cdiv (u * u)
        rw [← sc_mul] at k1
        exact le_trans (mul_le_mul' h h hv (le_trans hv h)) k1

/-- **The lower bound.** -/
theorem expLo_le (z : Int) : sc (expLo z) ≤ exp (sc z) := by
  unfold expLo
  split
  · rename_i hb
    rw [exp_eq_sqIter z]
    apply sqLo_le 128 _ _ hb
    refine le_trans ?_ (one_add_le_exp_of_mvt _)
    rw [sc_add, sc_P]
    exact add_le_add_left (sc_div_Q_le z) 1
  · rw [sc_zero]
    exact le_of_lt (exp_pos _)

private theorem le_of_mul_le_mul_right' {a b c : Real} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  have hi : c * (1 / c) = 1 := mul_inv c (ne_of_gt hc)
  have k := mul_le_mul_of_nonneg_right h (le_of_lt (one_div_pos_of_pos hc))
  rw [mul_assoc, mul_assoc, hi, mul_one_ax, mul_one_ax] at k
  exact k

theorem le_mul_cdivBy (a d : Int) (hd : 0 < d) : a ≤ d * cdivBy a d := by
  have h0 := mul_ediv_le (-a) d hd
  unfold cdivBy
  rw [Int.mul_neg]
  omega

/-- `exp x ≤ 1 / (1 - x)`, at the first base: `exp (s / 2^128) ≤ sc (⌈P² / d⌉)`, `d = P - ⌈z / Q⌉ > 0`. -/
theorem exp_le_base (z : Int) (hd : 0 < P - cdivBy z Q) :
    exp (sc z * ulpp 8) ≤ sc (cdivBy (P * P) (P - cdivBy z Q)) := by
  generalize hx : sc z * ulpp 8 = x
  generalize hdd : P - cdivBy z Q = d at hd
  generalize hu : cdivBy (P * P) d = u
  have hxle : x ≤ sc (cdivBy z Q) := hx ▸ le_sc_cdivBy_Q z
  -- `sc d ≤ 1 - x`, and `0 < sc d`
  have hsd : sc d ≤ 1 - x := by
    rw [← hdd, show P - cdivBy z Q = P + -cdivBy z Q by omega, sc_add, sc_neg, sc_P, sub_def]
    exact add_le_add_left (neg_le_neg hxle) 1
  have hsd0 : 0 < sc d := by
    have k := sc_le (show (1 : Int) ≤ d by omega)
    have one : sc 1 = ulpp 68 := by unfold sc; rw [ic_one, one_mul_thm]
    rw [one] at k
    exact lt_of_lt_of_le (ulpp_pos 68) k
  have hc : 0 < 1 - x := lt_of_lt_of_le hsd0 hsd
  -- `exp x (1 - x) ≤ 1`
  have h1 : exp x * (1 - x) ≤ 1 := by
    have t : 1 - x ≤ exp (-x) := by
      rw [sub_def]
      exact one_add_le_exp_of_mvt (-x)
    have k := mul_le_mul_of_nonneg_left t (le_of_lt (exp_pos x))
    rw [← exp_add, show x + -x = (0 : Real) by mach_mpoly [x], exp_zero] at k
    exact k
  -- `1 ≤ sc u · sc d ≤ sc u (1 - x)`
  have hud : P * P ≤ d * u := hu ▸ le_mul_cdivBy (P * P) d (by omega)
  have hu0 : 0 ≤ u := by
    rcases Int.lt_or_le u 0 with hneg | hpos
    · exfalso
      have m := Int.mul_le_mul_of_nonneg_left (show u ≤ 0 by omega) (show 0 ≤ d by omega)
      have pp : 0 < P * P := Int.mul_pos P_pos P_pos
      omega
    · exact hpos
  have h2 : 1 ≤ sc u * sc d := by
    rw [sc_mul, Int.mul_comm]
    have k := sc2_le hud
    rw [← sc_mul, sc_P, one_mul_thm] at k
    exact k
  have h3 : sc u * sc d ≤ sc u * (1 - x) := mul_le_mul_of_nonneg_left hsd (sc_nonneg hu0)
  exact le_of_mul_le_mul_right' (le_trans h1 (le_trans h2 h3)) hc

/-- **The upper bound.** -/
theorem le_expHi {z h : Int} (hh : expHi z = some h) : exp (sc z) ≤ sc h := by
  unfold expHi at hh
  split at hh
  · rename_i hd
    -- not `cases hh`: unifying `some (sqHi 128 _) = some h` unfolds the 128 squarings
    rw [← Option.some.inj hh, exp_eq_sqIter z]
    exact sqHi_ge 128 _ _ (le_of_lt (exp_pos _)) (exp_le_base z hd)
  · cases hh

end CertCheck
end Real
end MachLib
