import MachLib.CertCheck.Specimen
import MachLib.CertCheck.ExpWalk

/-!
# What a `walkR ... = some (lo', hi')` from the kernel means (L1b; RULINGS LC5)

Proved once: the walk's two constants are `ExpBounds`' enclosure of `exp(2^-16)`; one step keeps an enclosure of
`exp` one word on (`exp_add`, a floored and a ceiled product); a word the walk accepts meets the bound; so a run the
kernel returns `some` for meets the bound at each of its words and hands on an enclosure at the next word.
-/

namespace MachLib
namespace Real
namespace CertCheck

open FxSym (pow16 ulpp)

/-- The exp module on an input word, as the certificate takes it: the word's low 24 bits in, the signed word out. -/
def expR (w : Int) : Int := ExpUnitN.toS18 (ExpUnitN.expN (w % 16777216).toNat)

/-- `X` lies in `[lo, hi]` at scale `2^-1088`. -/
def Encl (lo hi : Nat) (X : Real) : Prop := sc (lo : Int) ≤ X ∧ X ≤ sc (hi : Int)

/-! ## The constants -/

theorem P_nat : (ExpWalk.P : Int) = P := by decide +kernel
theorem Wd_nat : (ExpWalk.Wd : Int) = Wd := by decide +kernel
theorem CLO_eq : expLo Wd = (ExpWalk.CLO : Int) := by decide +kernel
theorem CHI_eq : expHi Wd = some (ExpWalk.CHI : Int) := by decide +kernel

/-- `exp(2^-16)` enclosed by the walk's constants. -/
theorem c_encl : Encl ExpWalk.CLO ExpWalk.CHI (exp (sc Wd)) :=
  ⟨CLO_eq ▸ expLo_le Wd, le_expHi CHI_eq⟩

/-! ## One step -/

theorem stepLo_int (lo : Nat) : ((ExpWalk.stepLo lo : Nat) : Int) = fdiv ((lo : Int) * ExpWalk.CLO) := by
  show (((lo * ExpWalk.CLO) >>> 1088 : Nat) : Int) = (lo : Int) * ExpWalk.CLO / P
  rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 1088 = ExpWalk.P by decide +kernel, ← P_nat]
  push_cast
  rfl

theorem stepHi_int (hi : Nat) : ((ExpWalk.stepHi hi : Nat) : Int) = cdiv ((hi : Int) * ExpWalk.CHI) := by
  show (((hi * ExpWalk.CHI + (ExpWalk.P - 1)) >>> 1088 : Nat) : Int) = -((-((hi : Int) * ExpWalk.CHI)) / P)
  rw [Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 1088 = ExpWalk.P by decide +kernel, ← P_nat]
  have hm : ((hi * ExpWalk.CHI : Nat) : Int) = (hi : Int) * ExpWalk.CHI := by push_cast; rfl
  rw [← hm]
  generalize hi * ExpWalk.CHI = m
  unfold ExpWalk.P
  omega

theorem step_encl {lo hi : Nat} {X : Real} (h : Encl lo hi X) :
    Encl (ExpWalk.stepLo lo) (ExpWalk.stepHi hi) (X * exp (sc Wd)) := by
  have hlo0 : 0 ≤ sc (lo : Int) := sc_nonneg (by omega)
  have hX0 : 0 ≤ X := le_trans hlo0 h.1
  have hc0 : 0 ≤ sc (ExpWalk.CHI : Int) := sc_nonneg (by omega)
  refine ⟨?_, ?_⟩
  · rw [stepLo_int]
    refine le_trans (sc_fdiv_le _) ?_
    rw [← sc_mul]
    exact mul_le_mul' h.1 c_encl.1 hlo0 (le_of_lt (exp_pos _))
  · rw [stepHi_int]
    refine le_trans ?_ (le_sc_cdiv _)
    rw [← sc_mul]
    exact mul_le_mul' h.2 c_encl.2 hX0 hc0

/-- `exp` one word on is `exp` here times `exp(2^-16)`. -/
theorem exp_next (w : Int) : exp (mant (w + 1)) = exp (mant w) * exp (sc Wd) := by
  rw [mant_sc, mant_sc, Int.add_mul, Int.one_mul, sc_add, exp_add]

/-! ## One word -/

/-- A word the walk accepts meets the bound: `|mant (expR w) - X| ≤ sc b` for the enclosed `X`. -/
theorem okE_meets {b lo hi : Nat} {w : Int} {X : Real} (h : ExpWalk.okE b (w % 16777216).toNat lo hi = true)
    (hX : Encl lo hi X) : abs (mant (expR w) - X) ≤ sc (b : Int) := by
  simp only [ExpWalk.okE, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.mul_eq, Nat.add_eq] at h
  obtain ⟨⟨hr, h1⟩, h2⟩ := h
  have hR : expR w = (ExpUnitN.expN (w % 16777216).toNat : Int) := by
    unfold expR ExpUnitN.toS18; rw [if_pos hr]
  generalize ExpUnitN.expN (w % 16777216).toNat = r at hr h1 h2 hR
  rw [hR, mant_sc, ← Wd_nat]
  have e1 : sc ((r : Int) * ExpWalk.Wd) ≤ sc (lo : Int) + sc (b : Int) := by
    rw [← sc_add]; exact sc_le (by exact_mod_cast h1)
  have e2 : sc (hi : Int) ≤ sc ((r : Int) * ExpWalk.Wd) + sc (b : Int) := by
    rw [← sc_add]; exact sc_le (by exact_mod_cast h2)
  apply abs_le_of
  · have := add_le_add_both e1 (le_refl (-X))
    have := le_trans this (add_le_add_both (le_refl (sc (lo : Int) + sc (b : Int))) (le_refl (-X)))
    generalize sc ((r : Int) * ExpWalk.Wd) = e at this e1 e2 ⊢
    have k := add_le_add_both hX.1 (le_refl (sc (b : Int) - X))
    have l1 : e + -X ≤ sc (lo : Int) + sc (b : Int) + -X := by
      have := add_le_add_both e1 (le_refl (-X)); exact this
    have l2 : sc (lo : Int) + sc (b : Int) + -X ≤ sc (b : Int) := by
      have := add_le_add_both hX.1 (le_refl (sc (b : Int) + -X))
      have q1 : sc (lo : Int) + (sc (b : Int) + -X) = sc (lo : Int) + sc (b : Int) + -X := by
        mach_mpoly [sc (lo : Int), sc (b : Int), X]
      have q2 : X + (sc (b : Int) + -X) = sc (b : Int) := by mach_mpoly [sc (b : Int), X]
      rwa [q1, q2] at this
    have q3 : e - X = e + -X := by mach_mpoly [e, X]
    rw [q3]; exact le_trans l1 l2
  · generalize sc ((r : Int) * ExpWalk.Wd) = e at e1 e2 ⊢
    have l1 : X + -e ≤ sc (hi : Int) + -e := add_le_add_both hX.2 (le_refl (-e))
    have l2 : sc (hi : Int) + -e ≤ sc (b : Int) := by
      have := add_le_add_both e2 (le_refl (-e))
      have q : e + sc (b : Int) + -e = sc (b : Int) := by mach_mpoly [e, sc (b : Int)]
      rwa [q] at this
    have q3 : -(e - X) = X + -e := by mach_mpoly [e, X]
    rw [q3]; exact le_trans l1 l2

/-! ## Runs -/

/-- The pattern of word `w`, one word on. -/
theorem pat_succ (w : Int) : ((w % 16777216).toNat + 1) % 16777216 = ((w + 1) % 16777216).toNat := by
  omega

theorem pat_add (w : Int) (j : Nat) : ((w % 16777216).toNat + j) % 16777216 = ((w + (j : Int)) % 16777216).toNat := by
  omega

theorem walk_sound {b : Nat} : ∀ {n : Nat} {w : Int} {lo hi lo' hi' : Nat},
    ExpWalk.walk b (w % 16777216).toNat n lo hi = some (lo', hi') → Encl lo hi (exp (mant w)) →
    (∀ k : Nat, k < n → abs (mant (expR (w + k)) - exp (mant (w + k))) ≤ sc (b : Int)) ∧
      Encl lo' hi' (exp (mant (w + n)))
  | 0, w, lo, hi, lo', hi', h, hX => by
      simp only [ExpWalk.walk, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun k hk => absurd hk (Nat.not_lt_zero k), by simpa using hX⟩
  | n + 1, w, lo, hi, lo', hi', h, hX => by
      simp only [ExpWalk.walk] at h
      cases hok : ExpWalk.okE b (w % 16777216).toNat lo hi with
      | false => rw [hok] at h; simp at h
      | true =>
          rw [hok] at h
          have h' : ExpWalk.walk b ((w + 1) % 16777216).toNat n (ExpWalk.stepLo lo) (ExpWalk.stepHi hi) =
              some (lo', hi') := by rw [← pat_succ]; exact h
          have hX' := step_encl hX
          rw [← exp_next] at hX'
          obtain ⟨ih1, ih2⟩ := walk_sound h' hX'
          refine ⟨fun k hk => ?_, ?_⟩
          · cases k with
            | zero => simpa using okE_meets hok hX
            | succ k =>
                have := ih1 k (by omega)
                rwa [show w + 1 + (k : Int) = w + ((k + 1 : Nat) : Int) by push_cast; omega] at this
          · rwa [show w + 1 + (n : Int) = w + ((n + 1 : Nat) : Int) by push_cast; omega] at ih2

theorem walkR_sound {b : Nat} : ∀ {f n : Nat} {w : Int} {lo hi lo' hi' : Nat},
    ExpWalk.walkR b f (w % 16777216).toNat n lo hi = some (lo', hi') → Encl lo hi (exp (mant w)) →
    (∀ k : Nat, k < n → abs (mant (expR (w + k)) - exp (mant (w + k))) ≤ sc (b : Int)) ∧
      Encl lo' hi' (exp (mant (w + n)))
  | 0, n, w, lo, hi, lo', hi', h, hX => walk_sound h hX
  | f + 1, n, w, lo, hi, lo', hi', h, hX => by
      simp only [ExpWalk.walkR] at h
      cases h1 : ExpWalk.walkR b f (w % 16777216).toNat (Nat.div n 2) lo hi with
      | none => rw [h1] at h; simp at h
      | some p =>
          obtain ⟨l, hm⟩ := p
          rw [h1] at h
          have h' : ExpWalk.walkR b f ((w + ((n / 2 : Nat) : Int)) % 16777216).toNat (n - n / 2) l hm =
              some (lo', hi') := by rw [← pat_add]; exact h
          obtain ⟨a1, a2⟩ := walkR_sound h1 hX
          obtain ⟨b1, b2⟩ := walkR_sound h' a2
          refine ⟨fun k hk => ?_, ?_⟩
          · by_cases hk2 : k < n / 2
            · exact a1 k hk2
            · have := b1 (k - n / 2) (by omega)
              rwa [show w + ((n / 2 : Nat) : Int) + ((k - n / 2 : Nat) : Int) = w + (k : Int) by omega] at this
          · rwa [show w + ((n / 2 : Nat) : Int) + ((n - n / 2 : Nat) : Int) = w + (n : Int) by omega] at b2

/-- A segment's run, as the generated files state it: the pattern given as a literal. -/
theorem seg_step {b f n u : Nat} {w : Int} {lo hi lo' hi' : Nat} (hu : (w % 16777216).toNat = u)
    (h : ExpWalk.walkR b f u n lo hi = some (lo', hi')) (hX : Encl lo hi (exp (mant w))) :
    (∀ k : Nat, k < n → abs (mant (expR (w + k)) - exp (mant (w + k))) ≤ sc (b : Int)) ∧
      Encl lo' hi' (exp (mant (w + n))) :=
  walkR_sound (hu ▸ h) hX

/-- The first word's enclosure, from `ExpBounds`. -/
theorem encl_of {w : Int} {lo hi : Nat} (h1 : expLo (w * Wd) = (lo : Int)) (h2 : expHi (w * Wd) = some (hi : Int)) :
    Encl lo hi (exp (mant w)) := by
  rw [mant_sc]
  exact ⟨h1 ▸ expLo_le _, le_expHi h2⟩

end CertCheck
end Real
end MachLib
