import Noiseberg.Combine
import Noiseberg.Physical
import Noiseberg.TrialAssembly
import Noiseberg.LayerPowerTail

namespace Noiseberg.Coding
open MeasureTheory States
noncomputable section

theorem active_exists (a : ℝ) (ha : a ^ 2 = 1 / 2) (r : Rx) (k : Fin 3) (s : Phase) :
    MetricExists a r k (some s) := by
  obtain ⟨hx, hy, hr, hi⟩ := physical_stage s r a ha (idx k) k.isLt
  have mx := physicalInput_measurable r (idx k)
  have my := physicalObs_measurable a r k.val
  let f : ℝ → ℝ := fun x => physicalGain a (idx k) * x
  have mf : Measurable f := measurable_id.const_mul _
  refine ⟨stageMetric s r k.val _ f mf, ?_,
    stageMetric_score_mean s r k.val _ f mf mx my hx hy hr hi⟩
  exact (Likelihood.score_measurable _).comp (my.prodMk mx)

theorem trials (a : ℝ) (ha : a ^ 2 = 1 / 2) :
    ∃ V : ℝ, ∀ n, HasMargins n → uniformTrial n a a 512000 6400 (trialBound n V) := by
  obtain ⟨V, hV⟩ := combine_tests a (active_exists a ha) energyVarianceBound
    (fun r _ hn => energyTail_layers r hn)
  exact ⟨V, fun n hn => channelTrial (hV n hn)⟩

end
end Noiseberg.Coding
#print axioms Noiseberg.Coding.trials
