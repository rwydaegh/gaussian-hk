import Noiseberg.DenseWitness

/-! E-state enclosures for twice the relative entropy, rounded outwards at 35 places.
DenseBounds verifies these rational endpoints from the six coefficient tables. -/

namespace Noiseberg.Dense

open Noiseberg.States

def outputLo : Rx → ℕ → ℚ
  | .one, 0 => 856071277415895999101197 / 10^35
  | .one, 1 => 5769027666000973320868595540 / 10^35
  | .one, 2 => 53796062733888622609156487146 / 10^35
  | .two, 0 => 939829987513181545710116 / 10^35
  | .two, 1 => 1147469490305733441745518 / 10^35
  | .two, 2 => 53783513535335634839938289495 / 10^35
  | _, _ => 0

def outputHi : Rx → ℕ → ℚ
  | .one, 0 => 856071277415895999101203 / 10^35
  | .one, 1 => 5769027666009353997899724304 / 10^35
  | .one, 2 => 53796062769392247540994177114 / 10^35
  | .two, 0 => 939829987513181545710125 / 10^35
  | .two, 1 => 1147469490305733441745526 / 10^35
  | .two, 2 => 53783513570806085078198084240 / 10^35
  | _, _ => 0

end Noiseberg.Dense
