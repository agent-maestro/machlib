import MachLib.CertCheck.Cover

/-!
# The contracts can be met (a specimen for `certificate_sound`)

`certificate_sound` holds for any exp and reciprocal modules meeting the certificate's contracts. If no module met
them, it would hold vacuously. Here two modules are exhibited that meet every contract whose bound is at least half
an `ulp` and whose reciprocal words are positive (`contractsOK`): each returns a word nearest the true value
(`nearExp`, `nearRec`), which is within half an `ulp` of it. They are noncomputable (they choose a word by the
Archimedean property, `archimedean`); they are not the hardware's modules, only proof that the hypotheses can hold.
-/

namespace MachLib
namespace Real
namespace CertCheck

open FxSym (pow16 ulpp)

private theorem bracket : ∀ (M : Nat) (z : Real), 0 ≤ z → z < natCast M →
    ∃ n : Nat, natCast n ≤ z ∧ z < natCast (n + 1)
  | 0, z, hz, h => by
      rw [natCast_zero] at h
      exact absurd (lt_of_le_of_lt hz h) (lt_irrefl_ax 0)
  | k + 1, z, hz, h => by
      rcases lt_total z (natCast k) with hlt | heq | hgt
      · exact bracket k z hz hlt
      · exact ⟨k, by rw [heq]; exact le_refl _, h⟩
      · exact ⟨k, le_of_lt hgt, h⟩

private theorem scale65536' : natCast 65536 * ulp = 1 := by
  have h : 2 ^ RTL.FRAC = 65536 := by decide
  rw [← h]
  exact ulp_scale

private theorem ulp_eq_sc : ulp = sc Wd := by
  rw [ulp_eq, sc_eq_sc2]

private theorem half_add_half : sc (Wd / 2) + sc (Wd / 2) = ulp := by
  rw [← sc_add, show Wd / 2 + Wd / 2 = Wd by decide +kernel, ulp_eq_sc]

/-- Every nonnegative real has a word within half an `ulp` of it. -/
theorem nearest_word (y : Real) (hy : 0 ≤ y) : ∃ n : Int, abs (mant n - y) ≤ sc (Wd / 2) := by
  have h0 : 0 ≤ sc (Wd / 2) := sc_nonneg (by decide +kernel)
  have hz : 0 ≤ (y + sc (Wd / 2)) * natCast 65536 := by
    have := add_le_add_both hy h0
    rw [add_zero] at this
    exact mul_nonneg this (natCast_nonneg _)
  obtain ⟨M, hM⟩ := archimedean ((y + sc (Wd / 2)) * natCast 65536)
  obtain ⟨n, hn1, hn2⟩ := bracket M _ hz hM
  refine ⟨(n : Int), ?_⟩
  have hu : 0 ≤ ulp := le_of_lt ulp_pos
  have hm : mant (n : Int) = natCast n * ulp := by unfold mant; rw [ic_ofNat]
  have back : (y + sc (Wd / 2)) * natCast 65536 * ulp = y + sc (Wd / 2) := by
    rw [mul_assoc, scale65536', mul_one_ax]
  -- mant n ≤ y + h
  have k1 : mant (n : Int) ≤ y + sc (Wd / 2) := by
    rw [hm, ← back]
    exact mul_le_mul_of_nonneg_right hn1 hu
  -- y + h ≤ mant n + ulp
  have k2 : y + sc (Wd / 2) ≤ mant (n : Int) + ulp := by
    have := mul_le_mul_of_nonneg_right (le_of_lt hn2) hu
    rw [back, natCast_succ] at this
    rw [hm]
    have e : (natCast n + 1) * ulp = natCast n * ulp + ulp := by mach_mpoly [natCast n, ulp]
    rwa [e] at this
  apply abs_le_of
  · have := add_le_add_both k1 (le_refl (-y))
    have e1 : mant (n : Int) + -y = mant (n : Int) - y := by mach_mpoly [mant (n : Int), y]
    have e2 : y + sc (Wd / 2) + -y = sc (Wd / 2) := by mach_mpoly [y, sc (Wd / 2)]
    rwa [e1, e2] at this
  · have := add_le_add_both k2 (le_refl (-(mant (n : Int)) - sc (Wd / 2)))
    have e1 : y + sc (Wd / 2) + (-(mant (n : Int)) - sc (Wd / 2)) = -(mant (n : Int) - y) := by
      mach_mpoly [y, sc (Wd / 2), mant (n : Int)]
    have e2 : mant (n : Int) + ulp + (-(mant (n : Int)) - sc (Wd / 2)) = sc (Wd / 2) := by
      rw [← half_add_half]
      mach_mpoly [mant (n : Int), sc (Wd / 2)]
    rwa [e1, e2] at this

theorem mant_pos {w : Int} (h : 0 < w) : 0 < mant w := by
  rw [mant_sc]
  have := sc_lt (Int.mul_pos h Wd_pos)
  rwa [sc_zero] at this

/-- An exp module: a word nearest `exp` of the input word's value. -/
noncomputable def nearExp (w : Int) : Int :=
  Classical.choose (nearest_word (exp (mant w)) (le_of_lt (exp_pos _)))

/-- A reciprocal module: a word nearest `1 /` the input word's value, at positive words. -/
noncomputable def nearRec (w : Int) : Int :=
  if h : 0 < w then Classical.choose (nearest_word (1 / mant w) (le_of_lt (one_div_pos_of_pos (mant_pos h))))
  else 0

/-- Every contract's bound is at least half an `ulp`, and every reciprocal contract's words are positive. -/
def contractsOK (ts : List (Piece × Int)) : Bool :=
  ts.all fun q => decide (Wd / 2 ≤ q.1.expC.bound) && decide (Wd / 2 ≤ q.1.recC.bound) && decide (0 < q.1.recC.wlo)

/-- **The specimen meets every contract.** -/
theorem specimen_meets {ts : List (Piece × Int)} (h : contractsOK ts = true) :
    (∀ q ∈ ts, ExpMeets nearExp q.1.expC) ∧ (∀ q ∈ ts, RecMeets nearRec q.1.recC) := by
  constructor
  · intro q hq w _ _
    have hc := (List.all_eq_true.mp h) q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact le_trans (Classical.choose_spec (nearest_word (exp (mant w)) (le_of_lt (exp_pos _))))
      (sc_le hc.1.1)
  · intro q hq w hw _
    have hc := (List.all_eq_true.mp h) q hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hpos : 0 < w := by omega
    unfold nearRec
    rw [dif_pos hpos]
    exact le_trans
      (Classical.choose_spec (nearest_word (1 / mant w) (le_of_lt (one_div_pos_of_pos (mant_pos hpos)))))
      (sc_le hc.1.2)

/-- A box whose entries are nonempty contains its low corner. -/
theorem inBox_lo {box : List (Int × Int)} (h : ∀ i b, boxGet box i = some b → b.1 ≤ b.2) :
    InBox box (fun i => ((boxGet box i).map Prod.fst).getD 0) := by
  intro i b hb
  simp only [hb, Option.map, Option.getD]
  exact ⟨Int.le_refl _, h i b hb⟩

theorem boxGet_mem : ∀ (l : List (Int × Int)) (i : Nat) (b : Int × Int), boxGet l i = some b → b ∈ l
  | [], _, _, h => by simp [boxGet] at h
  | c :: _, 0, b, h => by
      simp only [boxGet, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
  | c :: l, i + 1, b, h => by
      simp only [boxGet] at h
      exact List.mem_cons_of_mem c (boxGet_mem l i b h)

/-- Every entry of the box is a nonempty range. -/
def boxOK (box : List (Int × Int)) : Bool := box.all fun b => decide (b.1 ≤ b.2)

/-- A box that `boxOK` admits contains its low corner. -/
theorem inBox_lo' {box : List (Int × Int)} (h : boxOK box = true) :
    InBox box (fun i => ((boxGet box i).map Prod.fst).getD 0) :=
  inBox_lo fun i b hb => by
    have := (List.all_eq_true.mp h) b (boxGet_mem box i b hb)
    simpa using this

end CertCheck
end Real
end MachLib
