import MachLib.CertCheck.ExpUnitN

/-!
# `exp` walked word by word, for the kernel (L1b; RULINGS LC5)

`exp` at consecutive input words differs by the factor `exp(2^-16)`: `exp((w+1) 2^-16) = exp(w 2^-16) exp(2^-16)`
(`exp_add`). So one enclosure of `exp` at a range's first word and one of `exp(2^-16)` -- each from `ExpBounds`'s
squarings, checked once -- give an enclosure at every later word by one floored and one ceiled product, at the
certificate's scale `2^-1088`, in `Nat`. `okE` holds a word's module output within the bound of the enclosure;
`walk` checks a run of words, carrying the enclosure; `walkR` splits a run as `RecipN.rangeN` does.
-/

namespace MachLib.Real.CertCheck.ExpWalk

open ExpUnitN (expN)

/-- `2^1088` and `2^1072`, the certificate's scale and a word's. -/
def P : Nat := 3316158518186977171087283760642741158699936149735704467159471849921418683482035763477878926564345847729145083728966646356210626353328840324989147544629059746554141479347263264595425816446455256534872353644097455203319930608430165174159005378955830171087831965898486080345430665055936553487340789901656166618033483630075818541056
def Wd : Nat := 50600563326827654588123836679729326762389162441035529589225339506857584891998836722990095925359281123796769466079202977847452184346448369216753349985184627480379356069141590341116726935523304085309941919618186267140501870856173174654525838912289889085202514128089692388083353653807625633046581877161501565826926935273373696
/-- `ExpBounds.expLo 2^1072` and `expHi 2^1072`: `exp(2^-16)` enclosed at scale `2^-1088` (`ExpWalkSound` checks them). -/
def CLO : Nat := 3316209119136357623433518615338407077362961080111029677016571441315874411108385461391814033266635437341431462950755679732962305063463645397698508064539592187092011876599082047193452991394686047769870228283403297391465468999548443613221006876129986038495029446013489009289357381821108572754860029789319851275469093307388393291678
def CHI : Nat := 3316209119136357623433518615338407077362961080113298719373029318404214505406836146450461288260372989702723267599156328247179471061114287010080434758514797479907201674281818225461071388789605570042937619431998702941691702757372322485698295044284868666326160794954940568545350148126006971631283819533717172225116368486201747823252

/-- The enclosure one word on: floored below, ceiled above. -/
def stepLo (lo : Nat) : Nat := Nat.shiftRight (Nat.mul lo CLO) 1088
def stepHi (hi : Nat) : Nat := Nat.shiftRight (Nat.add (Nat.mul hi CHI) (Nat.sub P 1)) 1088

/-- Word pattern `u`'s module output is non-negative and within `b` (scale `2^-1088`) of everything in `[lo, hi]`. -/
def okE (b u lo hi : Nat) : Bool :=
  let r := expN u
  let e := Nat.mul r Wd
  Nat.blt r 131072 && Nat.ble e (Nat.add lo b) && Nat.ble hi (Nat.add e b)

/-- Words `u, u+1, ...` (24-bit patterns) of a run of `n`, each `okE`; the enclosure after them, or none. -/
def walk (b : Nat) : Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | _, 0, lo, hi => some (lo, hi)
  | u, k + 1, lo, hi => cond (okE b u lo hi) (walk b (Nat.mod (Nat.add u 1) 16777216) k (stepLo lo) (stepHi hi)) none

/-- A run split in halves `f` times, the first half's enclosure carried into the second. -/
def walkR (b : Nat) : Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, u, n, lo, hi => walk b u n lo hi
  | f + 1, u, n, lo, hi =>
      match walkR b f u (Nat.div n 2) lo hi with
      | some (l, h) => walkR b f (Nat.mod (Nat.add u (Nat.div n 2)) 16777216) (Nat.sub n (Nat.div n 2)) l h
      | none => none

/-- `walkR`'s split, as its equation reads it. -/
theorem walkR_split {b f u n lo hi l h l' h' : Nat}
    (h1 : walkR b f u (n / 2) lo hi = some (l, h))
    (h2 : walkR b f ((u + n / 2) % 16777216) (n - n / 2) l h = some (l', h')) :
    walkR b (f + 1) u n lo hi = some (l', h') := by
  show (match walkR b f u (Nat.div n 2) lo hi with
      | some (l, h) => walkR b f (Nat.mod (Nat.add u (Nat.div n 2)) 16777216) (Nat.sub n (Nat.div n 2)) l h
      | none => none) = some (l', h')
  rw [show Nat.div n 2 = n / 2 from rfl, h1]
  exact h2

end MachLib.Real.CertCheck.ExpWalk
