/-!
# `eml_exp_unit` as bit patterns, for the kernel (Forge's LEAN_CHECKER_PLAN, L1b; RULINGS LC5)

Forge's C twin of `eml_exp_unit` (`hardware/model/c/eml_exp_unit.c`, constants and tables from
`hardware/model/twins.py` at WIDTH 24, FRAC 16) on the words the hardware holds, as `RecipN` does for the reciprocal:
an `n`-bit word is its two's-complement pattern, a `Nat` below `2^n`; every step is a `Nat` primitive the kernel
evaluates with GMP. The two tables (129 and 64 words, each below `2^24`) are one `Nat` literal each, 24 bits a word,
read with a shift and a mask (a list literal that long times out in elaboration).

The twin, step by step: the clamp of the signed input into `[XLO, XHI] = [-524288, 256]` (`[-8, 1/256]`), read as a
20-bit word `w`; `a = {~w[19], w[18:12]}`, `mid = w[11:6]`, `low = w[5:0]`; `t1 = T1[a]` (0 past 128), `d2 = D2[mid]`;
`pa = t1 * d2` (43 bits), `p = (t1 << 20) + pa` (46), `p25 = p >>> 20` (25), `qa = p25 * low` (32),
`y = p + (qa << 4)` (47), `rnd = y + 2^26` (47), the word `rnd >>> 27` read in 18 bits, signed.

**What ties this to the RTL is testing**, as for `RecipN`: the twin equals the module on every word under Verilator
(Forge's `model` evidence); this file equals the twin on the words the probes run.
-/

namespace MachLib.Real.CertCheck.ExpUnitN

/-- `T1`, 129 words of 24 bits, word `i` at bit `24 i`. -/
def T1 : Nat := 48734510058418449733049435183746307516129959507895025020121975412952937980637878066523592485908626141456413943581515971339711003487767134879218972817757430567387167880287910442237674606807791732674366968470996729678660367990879422479507395827936856773032947803912152696897059454608938904888883599987104639058389297454924137920129451409505479364864995461596326047480846527126699614767440207992224862435614471223215128041528384229512347423662834481713577118786551102201191009887756326895359492749015283701597160095868637712586993489102231827228928010130435546317391057778608263721714040637713389161744089447345459589240334467960331563418677980938719886620909183136247290902851335892311458630717056689251486654374516545068712636049007657141240405770990432438501022808159493863265164847484148635762850227745583696539884574156745659225714857415875745363921934047222567561472973352953585809658094414940710293995042595307320955588063529726
/-- `D2`, 64 words of 24 bits. -/
def D2 : Nat := 9559236625746262621184468479865894816289645320874267528585181310636831495208778795947177444537219338695215161383782214479966625862728856708983101449029923047788519694335498272281467045126999590572838596959964215134987359389752903742923062541994087250083442863599229705237539009500160171787757484679102691368395654293719248923189368876959380856294632681795732021971055130669234252319886984514383203931862402363762338475216083816571333051293005236215695085142016

def P18 : Nat := 262144
def P20 : Nat := 1048576
def P23 : Nat := 8388608
def P24 : Nat := 16777216
def P25 : Nat := 33554432
def P32 : Nat := 4294967296
def P43 : Nat := 8796093022208
def P46 : Nat := 70368744177664
def P47 : Nat := 140737488355328
/-- `XLO = -524288` as a 24-bit pattern is `2^24 - 524288`; as a 20-bit pattern, 524288. -/
def XLO24 : Nat := 16252928
def XLO20 : Nat := 524288
def XHI : Nat := 256

/-- Table word `i` (24 bits). -/
def tab (t i : Nat) : Nat := Nat.mod (Nat.shiftRight t (Nat.mul 24 i)) P24

/-- The clamp of a 24-bit pattern's signed value into `[XLO, XHI]`, as a 20-bit pattern. -/
def clamp20 (u : Nat) : Nat :=
  cond (Nat.blt u P23)
    (cond (Nat.blt XHI u) XHI (Nat.mod u P20))                      -- 0 <= x: above XHI clamps
    (cond (Nat.blt u XLO24) XLO20 (Nat.mod u P20))                  -- x < 0: below XLO clamps

/-- The module's word for the input word `xin` (its low 24 bits), as an 18-bit pattern. -/
def expN (xin : Nat) : Nat :=
  let w := clamp20 (Nat.mod xin P24)
  let a := Nat.add (Nat.mul (Nat.sub 1 (Nat.mod (Nat.shiftRight w 19) 2)) 128) (Nat.mod (Nat.shiftRight w 12) 128)
  let mid := Nat.mod (Nat.shiftRight w 6) 64
  let low := Nat.mod w 64
  let t1 := cond (Nat.ble a 128) (tab T1 a) 0
  let d2 := tab D2 mid
  let pa := Nat.mod (Nat.mul t1 d2) P43
  let p := Nat.mod (Nat.add (Nat.mod (Nat.shiftLeft t1 20) P46) pa) P46
  let p25 := Nat.mod (Nat.shiftRight p 20) P25
  let qa := Nat.mod (Nat.mul p25 low) P32
  let y := Nat.mod (Nat.add p (Nat.mod (Nat.shiftLeft qa 4) P47)) P47
  let rnd := Nat.mod (Nat.add y 67108864) P47
  Nat.mod (Nat.shiftRight rnd 27) P18

/-- An 18-bit pattern's signed value. -/
def toS18 (u : Nat) : Int := if u < 131072 then (u : Int) else (u : Int) - 262144

end MachLib.Real.CertCheck.ExpUnitN
