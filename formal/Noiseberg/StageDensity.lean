import Noiseberg.StageDensityDefs
import Noiseberg.StageDensityMarginal
import Noiseberg.Increments

/-! The true scalar likelihood scores have the certified means in ordinary
nats and finite second moments under the actual output laws. -/
namespace Noiseberg.States

open MeasureTheory ProbabilityTheory Coding

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x y : Ω → ℝ}

/-- The residual is what remains after removing the true input. Its
independence from that input identifies the output density used for scoring.
This applies to both signs of a cross gain and to silent inputs. -/
theorem stageMetric_score_mean (s : Phase) (r : Rx) (i : ℕ)
    (π : Measure ℝ) [IsProbabilityMeasure π] (signal : ℝ → ℝ) (hs : Measurable signal)
    (hx : Measurable x) (hy : Measurable y) (hxlaw : HasLaw x π μ)
    (hylaw : HasLaw y (scaledOutputLaw s r i) μ)
    (hrlaw : HasLaw (fun w => y w - signal (x w)) (scaledOutputLaw s r (i+1)) μ)
    (hi : IndepFun x (fun w => y w - signal (x w)) μ) :
    MemLp (fun w => (stageMetric s r i π signal hs).score (y w, x w)) 2 μ ∧
      (∫ w, (stageMetric s r i π signal hs).score (y w, x w) ∂μ) = increment s r i := by
  let A := stageMetric s r i π signal hs
  have he : (fun t => Real.log (A.output t)) =ᵐ[μ.map y]
      (fun t => Real.log (stagePDF s r i t)) := by
    rw [scaledOutputLaw_density] at hrlaw hylaw
    exact A.additive_output_log_ae hs (fun _ _ => rfl) hx hy hxlaw hrlaw hi
      (measurable_stagePDF s r i) (stagePDF_pos s r i) hylaw
  have hg : MemLp (fun t => Real.log (A.output t)) 2 (μ.map y) := by
    rw [memLp_congr_ae he, hylaw.map_eq]
    exact memLp_log_stagePDF s r i
  have hf : MemLp (fun t => Real.log (stagePDF s r (i+1) t)) 2
      (μ.map (fun w => y w - signal (x w))) := by
    rw [hrlaw.map_eq]
    exact memLp_log_stagePDF s r (i+1)
  obtain ⟨hl, hm⟩ := Likelihood.additive_score_mean π signal (stagePDF s r (i+1)) hs
    (measurable_stagePDF s r (i+1)) (stagePDF_pos s r (i+1))
    (bounded_stagePDF s r (i+1)).choose_spec μ x y hx hy hf hg
  refine ⟨hl, hm.trans ?_⟩
  change (∫ z, Real.log (stagePDF s r (i+1) z) ∂μ.map (fun w => y w - signal (x w))) -
    (∫ z, Real.log (A.output z) ∂μ.map y) = _
  rw [integral_congr_ae he, hylaw.map_eq, hrlaw.map_eq, integral_log_stagePDF,
    integral_log_stagePDF, increment]
  ring

end Noiseberg.States

#print axioms Noiseberg.States.stageMetric_score_mean
