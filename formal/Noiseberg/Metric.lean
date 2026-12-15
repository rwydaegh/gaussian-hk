import Noiseberg.PhysicalSlots
import Noiseberg.Idle
import Noiseberg.StageDensity

namespace Noiseberg.Coding
open MeasureTheory States ProbabilityTheory
noncomputable section

def idx (k : Fin 3) : Fin 5 := ⟨k.val, by omega⟩

def MetricExists (a : ℝ) (r : Rx) (k : Fin 3) (s : Option Phase) : Prop :=
  ∃ m : Likelihood (physicalInputLaw s r (idx k)) ℝ,
    Measurable (fun x => m.score (physicalObs a r k.val x, physicalInput r (idx k) x)) ∧
    MemLp (fun x => m.score (physicalObs a r k.val x, physicalInput r (idx k) x)) 2 (physicalLaw s) ∧
    (∫ x, m.score (physicalObs a r k.val x, physicalInput r (idx k) x) ∂physicalLaw s) =
      scoreMean r k s

theorem idle_exists (a : ℝ) (r : Rx) (k : Fin 3) : MetricExists a r k none := by
  refine ⟨idleMetric _, ?_, idle_statistics _ _ _ _ _ _⟩
  simp only [Likelihood.score, idleMetric]
  exact measurable_const


end
end Noiseberg.Coding
