import Noiseberg.ChannelLawDef
import Noiseberg.OutputStats
import Noiseberg.Packing

/-! The density and scalar likelihood used at each stage of the receiver. -/
namespace Noiseberg.States

open MeasureTheory ProbabilityTheory Coding
noncomputable section

variable (s : Phase) (r : Rx) (i : ℕ)

def stagePDF : ℝ → ℝ :=
  scaledPolyPDF (outputPoly s r i) (Real.sqrt (outputVar s r i : ℝ))

private theorem scale_pos : 0 < Real.sqrt (outputVar s r i : ℝ) :=
  Real.sqrt_pos.mpr (outputVar_pos_real s r i)

theorem measurable_stagePDF : Measurable (stagePDF s r i) := measurable_scaledPolyPDF _ _

theorem stagePDF_pos (x : ℝ) : 0 < stagePDF s r i x := by
  obtain ⟨_, hm, hf⟩ := outputPoly_floor s r i
  exact scaledPolyPDF_pos _ (scale_pos s r i) hm hf x

theorem bounded_stagePDF : ∃ B, ∀ x, stagePDF s r i x ≤ B :=
  bounded_scaledPolyPDF _ (scale_pos s r i)

theorem scaledOutputLaw_density :
    scaledOutputLaw s r i = volume.withDensity (fun x => ENNReal.ofReal (stagePDF s r i x)) :=
  scaledPolyLaw_eq_withDensity _ (scale_pos s r i)

theorem memLp_log_stagePDF :
    MemLp (fun x => Real.log (stagePDF s r i x)) 2 (scaledOutputLaw s r i) := by
  obtain ⟨_, hm, hf⟩ := outputPoly_floor s r i
  exact memLp_log_scaledPolyPDF _ (scale_pos s r i) hm hf

theorem integral_log_stagePDF :
    (∫ x, Real.log (stagePDF s r i x) ∂scaledOutputLaw s r i) =
      (gaussianEntropy2 (outputPoly s r i) - Real.log (outputVar s r i : ℝ) -
        Real.log (2 * Real.pi) - 1) / 2 := by
  obtain ⟨_, hm, hf⟩ := outputPoly_floor s r i
  have he := integral_log_scaledPolyPDF _ (scale_pos s r i) hm hf
    (outputPoly_mass s r i) (outputPoly_second s r i)
  rw [Real.sq_sqrt (outputVar_pos_real s r i).le] at he
  exact he

/-- Average the next residual density over the input. This makes the
wrong-word likelihood ratio integrate to one for every observation. -/
def stageMetric (π : Measure ℝ) [IsProbabilityMeasure π] (signal : ℝ → ℝ)
    (hs : Measurable signal) : Likelihood π ℝ :=
  Likelihood.additive π signal (stagePDF s r (i+1)) hs (measurable_stagePDF s r (i+1))
    (stagePDF_pos s r (i+1)) (bounded_stagePDF s r (i+1)).choose_spec

end
end Noiseberg.States
