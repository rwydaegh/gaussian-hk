import Noiseberg.Books
import Noiseberg.ChannelLawSlots
import Noiseberg.LayerPower

/-! The two receivers see the same four inputs, in different decoding orders.
The fifth slot is the receiver's own noise. -/
namespace Noiseberg.Coding

open MeasureTheory ProbabilityTheory States
noncomputable section

def physicalInput (r : Rx) (i : Fin 5) (w : SentScalar) : ℝ :=
  match r with
  | .one => ![w.1.1.1, w.1.2.1, w.1.1.2, w.1.2.2, w.2.1] i
  | .two => ![w.1.2.1, w.1.1.1, w.1.2.2, w.1.1.2, w.2.2] i

def physicalGain (a : ℝ) (i : Fin 5) : ℝ := ![1, a, 1, a, 1] i

def physicalObs (a : ℝ) (r : Rx) (k : ℕ) (w : SentScalar) : ℝ :=
  let c := physicalInput r 0 w
  let d := physicalInput r 1 w
  let p := physicalInput r 2 w
  let q := physicalInput r 3 w
  let z := physicalInput r 4 w
  match k with
  | 0 => (c + p) + a * (d + q) + z
  | 1 => p + a * (d + q) + z
  | 2 => p + a * q + z
  | _ => a * q + z

abbrev physicalLaw (s : Option Phase) : Measure SentScalar :=
  (((commonLaw .one s).prod (privateLaw .one s)).prod
    ((commonLaw .two s).prod (privateLaw .two s))).prod
      ((gaussianReal 0 1).prod (gaussianReal 0 1))

def physicalInputLaw (s : Option Phase) (r : Rx) (i : Fin 5) : Measure ℝ :=
  ![commonLaw r s, commonLaw (other r) s, privateLaw r s,
    privateLaw (other r) s, gaussianReal 0 1] i

instance physicalInputLaw_probability (s : Option Phase) (r : Rx) (i : Fin 5) :
    IsProbabilityMeasure (physicalInputLaw s r i) := by
  fin_cases i <;> simp [physicalInputLaw] <;> infer_instance

@[fun_prop]
theorem physicalInput_measurable (r : Rx) (i : Fin 5) : Measurable (physicalInput r i) := by
  unfold physicalInput; cases r <;> fin_cases i <;> simp <;> fun_prop

@[fun_prop]
theorem physicalObs_measurable (a : ℝ) (r : Rx) (k : ℕ) : Measurable (physicalObs a r k) := by
  have h := physicalInput_measurable r
  match k with
  | 0 => exact (((h 0).add (h 2)).add (((h 1).add (h 3)).const_mul a)).add (h 4)
  | 1 => exact ((h 2).add (((h 1).add (h 3)).const_mul a)).add (h 4)
  | 2 => exact ((h 2).add ((h 3).const_mul a)).add (h 4)
  | _ + 3 => exact ((h 3).const_mul a).add (h 4)

end
end Noiseberg.Coding
