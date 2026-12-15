import Noiseberg.Margins

namespace Noiseberg.Coding
open MeasureTheory Noiseberg.States
noncomputable section

/-- At an idle position the joint and product likelihoods coincide. -/
def idleMetric (π : Measure ℝ) [IsProbabilityMeasure π] : Likelihood π ℝ where
  conditional := fun _ => 1
  output := fun _ => 1
  conditional_pos := fun _ => one_pos
  output_pos := fun _ => one_pos
  conditional_meas := measurable_const
  output_meas := measurable_const
  integrable := fun _ => integrable_const _
  marginal := fun _ => by simp

theorem idle_statistics {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (π : Measure ℝ) [IsProbabilityMeasure π] (y x : Ω → ℝ) (r : Rx) (k : Fin 3) :
    MemLp (fun w => (idleMetric π).score (y w, x w)) 2 μ ∧
    (∫ w, (idleMetric π).score (y w, x w) ∂μ) = scoreMean r k none := by
  simp [Likelihood.score, idleMetric, scoreMean, phaseValue]

end
end Noiseberg.Coding
