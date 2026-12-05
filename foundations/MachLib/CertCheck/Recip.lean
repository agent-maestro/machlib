import MachLib.CertCheck.Core

/-!
# `eml_reciprocal`'s datapath, transcribed, and its contract decided word by word (Forge's LEAN_CHECKER_PLAN, L1a)

`thermal_settle_certificate` holds for ANY reciprocal module meeting the certificate's contracts. L1 proves that the
RTL's own module meets them. This file is L1a's first part: Forge's C twin of `eml_reciprocal`
(`hardware/model/c/eml_reciprocal.c`, constants from `hardware/model/twins.py` at WIDTH 24, FRAC 16) transcribed
operation for operation into `Int`, and a computable check that a word's reciprocal is within a bound of `1 / x`.

**What ties this to the RTL is testing, and it is said to be:** the twin equals the module on every word of the format
under Verilator (Forge's `model` evidence); this transcription equals the twin on every word it is run on (Forge's test).
The contract itself is then DECIDED here, by the kernel, word by word.

The twin's helpers in `Int`: `ft_wrap v n` is `v` reduced into the signed `n`-bit range (`wrap`); `ft_asr x s` is floor
division by `2^s`, which `Int`'s `/` is for a positive divisor (`asr`); the leading-one loop is `Nat.log2`.
-/

namespace MachLib.Real.CertCheck.Recip

/-- `v`'s low `n` bits read as a signed `n`-bit word (the twin's `ft_wrap`). -/
def wrap (n : Nat) (v : Int) : Int :=
  let m := v % ((2 : Int) ^ n)
  if (2 : Int) ^ (n - 1) ≤ m then m - (2 : Int) ^ n else m

/-- `x >>> s` (the twin's `ft_asr`): floor division by `2^s`. -/
def asr (x : Int) (s : Nat) : Int := x / ((2 : Int) ^ s)

/-! Constants at WIDTH 24, FRAC 16 (`twins.reciprocal(24, 16)`). -/
def TWO : Int := 131072
def LIN_C1 : Int := 92521
def LIN_C2 : Int := 30840
def FLOOR_AV : Int := 512
def SAT_POS : Int := 8388607
def SAT_NEG : Int := -8388608
def SEED_SHIFT : Nat := 31

/-- The twin's `er_round_q`: `t = p[FRAC+WIDTH-1:FRAC-1] + 1` in WIDTH+1 bits, the word `t >>> 1` in WIDTH bits. -/
def roundQ (p : Int) : Int :=
  wrap 24 (asr (wrap 25 (wrap 25 (asr p 15) + 1)) 1)

/-- One Newton step `y (2 - x y)`, each product rounded as the module rounds it. -/
def newton (x y : Int) : Int :=
  let b := roundQ (wrap 48 (x * y))
  roundQ (wrap 48 (y * wrap 25 (TWO - b)))

/-- The module's word for the input word `xin` (the twin's `forge_twin_eml_reciprocal`, WIDTH 24, FRAC 16). -/
def recip (xin : Int) : Int :=
  let x := wrap 24 xin
  let neg := decide (x < 0)
  let av : Nat := ((if neg then -x else x) % ((2 : Int) ^ 24)).toNat
  if ¬ ((av : Int) > FLOOR_AV) then (if neg then SAT_NEG else SAT_POS) else
    let sh : Nat := (SEED_SHIFT - Nat.log2 av) % 256
    let y0e : Int := if sh < 24 then wrap 24 ((2 : Int) ^ sh) else 0
    let m := wrap 24 (asr (wrap 48 (wrap 24 (av : Int) * y0e)) 15)
    let c2m := wrap 24 (asr (wrap 48 (LIN_C2 * m)) 16)
    let y0m := wrap 24 (asr (wrap 48 (y0e * wrap 25 (LIN_C1 - c2m))) 15)
    let y := if neg then wrap 24 (-y0m) else y0m
    newton x (newton x (newton x y))

/-- Word `w` (`w > 0`) meets a bound `b` (a number at scale `2^-1088`): `|recip w / 2^16 - 2^16 / w| <= b 2^-1088`,
cleared of denominators: `|recip w * w - 2^32| * 2^1088 <= b * w * 2^16`. -/
def okAt (b w : Int) : Bool :=
  decide (0 < w) &&
    decide (-(b * w * 65536) ≤ (recip w * w - 4294967296) * P) &&
    decide ((recip w * w - 4294967296) * P ≤ b * w * 65536)

/-- Every word of `[lo, lo + n)` meets `b`, one by one. -/
def runOK (b lo : Int) : Nat → Bool
  | 0 => true
  | k + 1 => okAt b lo && runOK b (lo + 1) k

/-- Every word of `[lo, lo + n)` meets `b`, split in halves `fuel` times (the kernel's recursion stays shallow). -/
def rangeOK (b lo : Int) : Nat → Nat → Bool
  | 0, n => runOK b lo n
  | f + 1, n => rangeOK b lo f (n / 2) && rangeOK b (lo + (n / 2 : Nat)) f (n - n / 2)

end MachLib.Real.CertCheck.Recip
