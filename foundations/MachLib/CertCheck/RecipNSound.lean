import MachLib.CertCheck.Specimen
import MachLib.CertCheck.RecipN

/-!
# What a `true` from `RecipN.rangeN` means: the reciprocal module meets its contract (L1a; RULINGS LC4)

`RecipN.rangeN m lo f n = true` is decided by the kernel on literals. This file proves, once, what it says: every word
`w` of `[lo, lo + n)` has `|mant (R w) - 1 / mant w| ≤ sc (m * 2^1019)`, where `R` is the module's word read as a
signed integer (`RecipN.toS`). That is `RecMeets R C` for a contract `C` whose bound is `m * 2^1019` at the
certificate's scale `2^-1088` -- the small-number form `m * 2^-69` of the same number.
-/

namespace MachLib
namespace Real
namespace CertCheck

open FxSym (pow16 ulpp)

/-- The reciprocal module on an input word, as the certificate takes it: the word's low 24 bits in, the signed word
out. -/
def recipR (w : Int) : Int := RecipN.toS (RecipN.recipN (w % 16777216).toNat)

/-! ## The runs: `true` holds at every word -/

theorem runN_sound {m : Nat} : ∀ {n lo : Nat}, RecipN.runN m lo n = true →
    ∀ k, k < n → RecipN.okN m (lo + k) = true
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, lo, h, k, hk => by
      simp only [RecipN.runN, Bool.and_eq_true] at h
      have h1 : RecipN.okN m lo = true := h.1
      have h2 : RecipN.runN m (lo + 1) n = true := h.2
      cases k with
      | zero => simpa using h1
      | succ k =>
          have := runN_sound h2 k (by omega)
          rwa [show lo + 1 + k = lo + (k + 1) by omega] at this

theorem rangeN_sound {m : Nat} : ∀ {f n lo : Nat}, RecipN.rangeN m lo f n = true →
    ∀ k, k < n → RecipN.okN m (lo + k) = true
  | 0, _, _, h, k, hk => runN_sound (by simpa [RecipN.rangeN] using h) k hk
  | f + 1, n, lo, h, k, hk => by
      simp only [RecipN.rangeN, Bool.and_eq_true] at h
      have h1 : RecipN.rangeN m lo f (n / 2) = true := h.1
      have h2 : RecipN.rangeN m (lo + n / 2) f (n - n / 2) = true := h.2
      by_cases hk2 : k < n / 2
      · exact rangeN_sound h1 k hk2
      · have := rangeN_sound h2 (k - n / 2) (by omega)
        rwa [show lo + n / 2 + (k - n / 2) = lo + k by omega] at this

/-! ## One word: the integers, then the reals -/

/-- `2^1072 = 2^1019 * 2^53`: the word scale is the bound's scale times the small form's. -/
def C1019 : Int := 2 ^ 1019

theorem Wd_split : Wd = C1019 * 9007199254740992 := by decide +kernel

theorem P_eq : P = 65536 * Wd := rfl

/-- A reciprocal word within `sc b` of `1 / mant w`, from integers alone: `|r w Wd^2 - P^2| ≤ b w Wd`. -/
theorem rec_of_int {r w b : Int} (hw : 0 < w)
    (h1 : r * Wd * (w * Wd) - P * P ≤ b * (w * Wd))
    (h2 : -(b * (w * Wd)) ≤ r * Wd * (w * Wd) - P * P) :
    abs (mant r - 1 / mant w) ≤ sc b := by
  have hmw : 0 < mant w := mant_pos hw
  have hne : mant w ≠ 0 := fun h => lt_irrefl_ax 0 (h ▸ hmw)
  have hu : mant w * (1 / mant w) = 1 := mul_inv (mant w) hne
  have u0 : 0 ≤ 1 / mant w := le_of_lt (one_div_pos_of_pos hmw)
  have one : (1 : Real) = sc2 (P * P) := by
    rw [← sc_eq_sc2]
    exact (FxSym.ic_pow16 68).symm
  have hX : mant r * mant w - 1 = sc2 (r * Wd * (w * Wd) - P * P) := by
    rw [mant_sc, mant_sc, sc_mul, one, Int.sub_eq_add_neg, sc2_add]
    have : sc2 (-(P * P)) = -sc2 (P * P) := by unfold sc2; rw [ic_neg]; mach_ring
    rw [this]; mach_ring
  have hB : sc b * mant w = sc2 (b * (w * Wd)) := by rw [mant_sc, sc_mul]
  have hnegB : sc2 (-(b * (w * Wd))) = -(sc b * mant w) := by
    rw [hB]; unfold sc2; rw [ic_neg]; mach_ring
  have up : mant r * mant w - 1 ≤ sc b * mant w := by rw [hX, hB]; exact sc2_le h1
  have dn : -(sc b * mant w) ≤ mant r * mant w - 1 := by rw [hX, ← hnegB]; exact sc2_le h2
  have e : mant r - 1 / mant w = (mant r * mant w - 1) * (1 / mant w) := by
    have : (mant r * mant w - 1) * (1 / mant w) = mant r * (mant w * (1 / mant w)) - 1 / mant w := by
      mach_ring
    rw [this, hu]; mach_ring
  have eb : sc b * mant w * (1 / mant w) = sc b := by rw [mul_assoc, hu, mul_one_ax]
  rw [e]
  apply abs_le_of
  · have := mul_le_mul_of_nonneg_right up u0
    rwa [eb] at this
  · have h := mul_le_mul_of_nonneg_right dn u0
    have e2 : -(sc b * mant w) * (1 / mant w) = -(sc b * mant w * (1 / mant w)) := by mach_ring
    rw [e2, eb] at h
    generalize (mant r * mant w - 1) * (1 / mant w) = t at h ⊢
    have := add_le_add_both h (le_refl (sc b - t))
    have l : -sc b + (sc b - t) = -t := by mach_mpoly [sc b, t]
    have rr : t + (sc b - t) = sc b := by mach_mpoly [sc b, t]
    rwa [l, rr] at this

/-- The integer side of one word: `okN` gives `rec_of_int`'s two inequalities at `b = m 2^1019`. -/
theorem okN_ints {m w : Nat} (h : RecipN.okN m w = true) :
    0 < w ∧ w < 8388608 ∧ RecipN.recipN w < 8388608 ∧
    (RecipN.recipN w : Int) * Wd * ((w : Int) * Wd) - P * P ≤ ((m : Int) * C1019) * ((w : Int) * Wd) ∧
    -(((m : Int) * C1019) * ((w : Int) * Wd)) ≤ (RecipN.recipN w : Int) * Wd * ((w : Int) * Wd) - P * P := by
  simp only [RecipN.okN, RecipN.T53, RecipN.T85, RecipN.P23, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq,
    Nat.mul_eq, Nat.add_eq] at h
  obtain ⟨⟨⟨⟨hw0, hw23⟩, hr⟩, hup⟩, hdn⟩ := h
  generalize RecipN.recipN w = r at hr hup hdn ⊢
  have hK : 0 ≤ C1019 * Wd := by decide +kernel
  have hWd := Wd_split
  have eL : (r : Int) * Wd * ((w : Int) * Wd) - P * P =
      (((r * w : Nat) : Int) * 9007199254740992 - 38685626227668133590597632) * (C1019 * Wd) := by
    rw [P_eq, Int.natCast_mul]; grind
  have eR : ((m : Int) * C1019) * ((w : Int) * Wd) = ((m * w : Nat) : Int) * (C1019 * Wd) := by
    rw [Int.natCast_mul]; grind
  have k1 : (((r * w : Nat) : Int) * 9007199254740992 - 38685626227668133590597632) ≤ ((m * w : Nat) : Int) := by
    omega
  have k2 : -((m * w : Nat) : Int) ≤ (((r * w : Nat) : Int) * 9007199254740992 - 38685626227668133590597632) := by
    omega
  refine ⟨hw0, hw23, hr, ?_, ?_⟩
  · rw [eL, eR]; exact Int.mul_le_mul_of_nonneg_right k1 hK
  · rw [eL, eR, ← Int.neg_mul]; exact Int.mul_le_mul_of_nonneg_right k2 hK

/-- One word meets the bound `sc (m 2^1019)`. -/
theorem okN_meets {m w : Nat} (h : RecipN.okN m w = true) :
    abs (mant (recipR w) - 1 / mant w) ≤ sc ((m : Int) * C1019) := by
  obtain ⟨hw0, hw23, hr, h1, h2⟩ := okN_ints h
  have hR : recipR (w : Int) = (RecipN.recipN w : Int) := by
    unfold recipR RecipN.toS RecipN.P23
    rw [show ((w : Int) % 16777216).toNat = w by omega, if_pos hr]
  rw [hR]
  exact rec_of_int (by omega) h1 h2

/-- **The reciprocal module meets a contract the kernel's run covers.** -/
theorem recipR_meets {m lo f n : Nat} (h : RecipN.rangeN m lo f n = true) (C : Contract)
    (hb : C.bound = (m : Int) * C1019) (hlo : (lo : Int) ≤ C.wlo) (hhi : C.whi < (lo : Int) + n) :
    RecMeets recipR C := by
  intro w h1 h2
  have hw : 0 ≤ w := by omega
  have := okN_meets (rangeN_sound h (w.toNat - lo) (by omega))
  rw [show lo + (w.toNat - lo) = w.toNat by omega, show ((w.toNat : Nat) : Int) = w by omega, ← hb] at this
  exact this

end CertCheck
end Real
end MachLib
