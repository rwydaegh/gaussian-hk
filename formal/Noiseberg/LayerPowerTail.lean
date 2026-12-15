import Noiseberg.LayerPowerMoments
import Noiseberg.ChannelTrial

/-! A single variance bound covers all four coordinate types at every block length. -/
open MeasureTheory ProbabilityTheory Noiseberg.States

namespace Noiseberg.Coding
noncomputable section

def energyVarianceBound (r : Rx) : ℝ :=
  ∑ s : Option Phase, variance pairEnergy (layerPair r s)

theorem energyVarianceBound_nonneg (r : Rx) : 0 ≤ energyVarianceBound r :=
  Finset.sum_nonneg fun _ _ => variance_nonneg _ _

theorem layerCoord (r : Rx) {n : ℕ} (i : Fin n) :
    MeasurePreserving (pairCoord i) ((commonWordLaw r n).prod (privateWordLaw r n))
      (layerPair r (phaseAt i)) :=
  pairCoord_measPreserving (fun t => commonLaw r (phaseAt t))
    (fun t => privateLaw r (phaseAt t)) i

set_option maxHeartbeats 600000 in
theorem energyTail_layers (r : Rx) {n : ℕ} (hn : 0 < n) :
    EnergyTail (commonWordLaw r n) (privateWordLaw r n) (budget r)
      (trialBound n (energyVarianceBound r)) := by
  refine EnergyTail.of_coordinates (u := commonWordLaw r n) (v := privateWordLaw r n)
    (power := budget r) (V := energyVarianceBound r) hn ?_ ?_ ?_ ?_
  · intro i
    have h := (layerPair_moments r (phaseAt i)).1.comp_measurePreserving (layerCoord r i)
    exact h
  · have h := pairStat_indep (n := n) (fun t => commonLaw r (phaseAt t))
      (fun t => privateLaw r (phaseAt t)) (fun _ => pairEnergy) (fun _ => pairEnergy_measurable)
    exact h
  · refine lt_of_eq_of_lt (congrArg (· + (n : ℝ) * testMargin) ?_) (scheduled_power_gap r hn)
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := layerCoord r i
    refine Eq.trans ?_ (layerPair_moments r (phaseAt i)).2
    rw [← h.map_eq, integral_map h.aemeasurable pairEnergy_measurable.aestronglyMeasurable]
    rfl
  · calc
      _ ≤ ∑ _i : Fin n, energyVarianceBound r := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact ((layerCoord r i).variance_fun_comp pairEnergy_measurable.aemeasurable).trans_le
          (Finset.single_le_sum (f := fun s => variance pairEnergy (layerPair r s))
            (fun _ _ => variance_nonneg _ _) (Finset.mem_univ (phaseAt i)))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end
end Noiseberg.Coding

#print axioms Noiseberg.Coding.energyTail_layers
