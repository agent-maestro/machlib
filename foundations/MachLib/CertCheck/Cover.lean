import MachLib.CertCheck.Rules

/-!
# A whole certificate: pieces that cover the box (Forge's LEAN_CHECKER_PLAN, G3)

A piecewise certificate splits its box by bisection and certifies each piece. `covers` checks, by computation, that a
bisection tree's leaves cover a box of words: a node sends the words at or below its cut to one side and the words
above it to the other, and a leaf's piece box must contain what reaches it. `certificate_sound` assembles it:
every piece checks with a bound at most `B`, the tree covers the box, so every word of the box is within `B`.

`tsShape` pins each piece's tree to thermal_settle's computation, `delta * exp(-t / tau)` over inputs 0, 1, 2, so the
theorem can state the model and the exact value as formulas rather than as trees.
-/

namespace MachLib
namespace Real
namespace CertCheck

/-! ## Boxes -/

/-- Replace entry `n` of a box by `f` of it. -/
def setAt : List (Int × Int) → Nat → (Int × Int → Int × Int) → List (Int × Int)
  | [], _, _ => []
  | b :: l, 0, f => f b :: l
  | b :: l, n + 1, f => b :: setAt l n f

theorem boxGet_setAt : ∀ (l : List (Int × Int)) (n i : Nat) (f : Int × Int → Int × Int),
    boxGet (setAt l n f) i = if i = n then (boxGet l n).map f else boxGet l i
  | [], n, i, f => by simp [setAt, boxGet]
  | b :: l, 0, 0, f => by simp [setAt, boxGet]
  | b :: l, 0, i + 1, f => by simp [setAt, boxGet]
  | b :: l, n + 1, 0, f => by simp [setAt, boxGet]
  | b :: l, n + 1, i + 1, f => by
      simp only [setAt, boxGet]
      rw [boxGet_setAt l n i f]
      simp

/-- Lowering entry `a`'s upper end to a cut at or above `x a` keeps `x` in the box. -/
theorem inBox_setHi {box : List (Int × Int)} {x : Nat → Int} {a : Nat} {m : Int} (hx : InBox box x)
    (hm : x a ≤ m) : InBox (setAt box a (fun b => (b.1, m))) x := by
  intro i b' h
  rw [boxGet_setAt] at h
  split at h
  · rename_i hi
    subst hi
    cases hb : boxGet box i with
    | none => simp [hb] at h
    | some b =>
        simp only [hb, Option.map, Option.some.injEq] at h
        subst h
        exact ⟨(hx i b hb).1, hm⟩
  · exact hx i b' h

/-- Raising entry `a`'s lower end to a cut at or below `x a` keeps `x` in the box. -/
theorem inBox_setLo {box : List (Int × Int)} {x : Nat → Int} {a : Nat} {m : Int} (hx : InBox box x)
    (hm : m ≤ x a) : InBox (setAt box a (fun b => (m, b.2))) x := by
  intro i b' h
  rw [boxGet_setAt] at h
  split at h
  · rename_i hi
    subst hi
    cases hb : boxGet box i with
    | none => simp [hb] at h
    | some b =>
        simp only [hb, Option.map, Option.some.injEq] at h
        subst h
        exact ⟨hm, (hx i b hb).2⟩
  · exact hx i b' h

theorem boxGet_lt : ∀ (l : List (Int × Int)) (i : Nat) (b : Int × Int), boxGet l i = some b → i < l.length
  | [], _, _, h => by simp [boxGet] at h
  | _ :: _, 0, _, _ => by simp
  | _ :: l, i + 1, b, h => by
      simp only [boxGet] at h
      have := boxGet_lt l i b h
      simp only [List.length_cons]
      omega

/-- Every entry of `pbox` contains the same entry of `box`. -/
def boxSub (box pbox : List (Int × Int)) : Bool :=
  (List.range pbox.length).all fun i =>
    match boxGet box i, boxGet pbox i with
    | some b, some b' => decide (b'.1 ≤ b.1) && decide (b.2 ≤ b'.2)
    | _, _ => false

theorem inBox_of_boxSub {box pbox : List (Int × Int)} {x : Nat → Int} (h : boxSub box pbox = true)
    (hx : InBox box x) : InBox pbox x := by
  intro i b' hb'
  have hi := (List.all_eq_true.mp h) i (List.mem_range.mpr (boxGet_lt pbox i b' hb'))
  cases hb : boxGet box i with
  | none => simp [hb, hb'] at hi
  | some b =>
      simp only [hb, hb', Bool.and_eq_true, decide_eq_true_eq] at hi
      have k := hx i b hb
      exact ⟨Int.le_trans hi.1 k.1, Int.le_trans k.2 hi.2⟩

/-! ## The bisection -/

/-- A bisection of a box: a leaf names a piece (its index); a node cuts input `axis` at the word `cut`, words at or
below it going low, words above it going high. -/
inductive Split where
  | leaf (i : Nat)
  | node (axis : Nat) (cut : Int) (lo hi : Split)

/-- The `i`th element. -/
def nth? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, n + 1 => nth? l n

theorem nth?_mem {α : Type} : ∀ (l : List α) (i : Nat) (a : α), nth? l i = some a → a ∈ l
  | [], _, _, h => by simp [nth?] at h
  | b :: _, 0, a, h => by
      simp only [nth?, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
  | b :: l, i + 1, a, h => by
      simp only [nth?] at h
      exact List.mem_cons_of_mem b (nth?_mem l i a h)

/-- The tree's leaves cover `box`: what reaches a leaf lies in its piece's box. -/
def covers (ts : List (Piece × Int)) : Split → List (Int × Int) → Bool
  | .leaf i, box =>
      match nth? ts i with
      | some q => boxSub box q.1.box
      | none => false
  | .node a m l r, box =>
      covers ts l (setAt box a (fun b => (b.1, m))) && covers ts r (setAt box a (fun b => (m + 1, b.2)))

theorem covers_sound (ts : List (Piece × Int)) : ∀ (s : Split) (box : List (Int × Int)) (x : Nat → Int),
    covers ts s box = true → InBox box x → ∃ q ∈ ts, InBox q.1.box x
  | .leaf i, box, x, h, hx => by
      simp only [covers] at h
      cases hq : nth? ts i with
      | none => simp [hq] at h
      | some q =>
          simp only [hq] at h
          exact ⟨q, nth?_mem ts i q hq, inBox_of_boxSub h hx⟩
  | .node a m l r, box, x, h, hx => by
      simp only [covers, Bool.and_eq_true] at h
      rcases Int.lt_or_le m (x a) with hr | hl
      · exact covers_sound ts r _ x h.2 (inBox_setLo hx (by omega))
      · exact covers_sound ts l _ x h.1 (inBox_setHi hx hl)

/-! ## thermal_settle -/

/-- thermal_settle's computation, `delta * exp(-t / tau)`, over inputs 0, 1, 2, with any claims. -/
def tsShape : CTree → Bool
  | .mul (.var 0 _) (.exp (.div (.neg (.var 1 _) _) (.var 2 _) _) _) _ => true
  | _ => false

theorem tsShape_eq {t : CTree} (h : tsShape t = true) : ∃ c0 c1 c2 c3 c4 c5 c6 : Int,
    t = .mul (.var 0 c0) (.exp (.div (.neg (.var 1 c1) c2) (.var 2 c3) c4) c5) c6 := by
  unfold tsShape at h
  split at h
  · exact ⟨_, _, _, _, _, _, _, rfl⟩
  · cases h

/-- Every piece checks with its bound, the bound is at most `B`, and the piece is thermal_settle's. -/
def allCheck (ts : List (Piece × Int)) (B : Int) : Bool :=
  ts.all fun q => checkPiece q.1 q.2 && decide (q.2 ≤ B) && tsShape q.1.tree

/-- Forge's fixed-point model of thermal_settle at the Q8.16 words `d`, `t`, `τ`, given the exp module `E` and the
reciprocal module `R`: `t` negated, times `R τ`, floored; `E` of that; times `d`, floored. -/
def tsModel (E R : Int → Int) (d t τ : Int) : Int := d * E ((-t) * R τ / 65536) / 65536

/-- **A certificate whose pieces check and cover the box is a bound over the whole box.** For any exp and
reciprocal modules meeting every piece's contracts, at every word of the box, Forge's model is within `B` of
`delta * exp(-t / tau)`, and the divide's, the exp's and the result's words are Q8.16 words. -/
theorem certificate_sound {ts : List (Piece × Int)} {s : Split} {box : List (Int × Int)} {B : Int}
    (hc : allCheck ts B = true) (hv : covers ts s box = true)
    {E R : Int → Int} (hE : ∀ q ∈ ts, ExpMeets E q.1.expC) (hR : ∀ q ∈ ts, RecMeets R q.1.recC)
    {x : Nat → Int} (hx : InBox box x) :
    abs (mant (tsModel E R (x 0) (x 1) (x 2)) - mant (x 0) * MachLib.Real.exp ((-mant (x 1)) / mant (x 2)))
        ≤ sc B ∧
      InQ ((-(x 1)) * R (x 2) / 65536) ∧ InQ (E ((-(x 1)) * R (x 2) / 65536)) ∧
      InQ (tsModel E R (x 0) (x 1) (x 2)) := by
  obtain ⟨q, hq, hin⟩ := covers_sound ts s box x hv hx
  have h1 := (List.all_eq_true.mp hc) q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨⟨hck, hb⟩, hs⟩ := h1
  obtain ⟨H, NO⟩ := checkPiece_sound' hck (hE q hq) (hR q hq) hin
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, ht⟩ := tsShape_eq hs
  rw [ht] at H NO
  simp only [NoOverflow] at NO
  exact ⟨le_trans H (sc_le hb), NO.2.1.1.2.2, NO.2.1.2, NO.2.2⟩

end CertCheck
end Real
end MachLib
