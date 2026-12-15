import Noiseberg.ChannelTrial
import Noiseberg.PhysicalSlots
import Noiseberg.Margins

/-! Lift a single receiver's local likelihood test to an entire schedule.
The sum of the four phase variances covers every block length, including
the idle coordinates. -/
namespace Noiseberg.Coding

open MeasureTheory ProbabilityTheory Noiseberg.States
noncomputable section

abbrev scheduledLaw (n : ℕ) :=
  sentLaw (commonWordLaw .one n) (privateWordLaw .one n)
    (commonWordLaw .two n) (privateWordLaw .two n) (pairNoise n)

theorem scheduledCoord {n : ℕ} (i : Fin n) :
    MeasurePreserving (sentCoord i) (scheduledLaw n) (physicalLaw (phaseAt i)) :=
  sentCoord_measPreserving (fun t => commonLaw .one (phaseAt t))
    (fun t => privateLaw .one (phaseAt t)) (fun t => commonLaw .two (phaseAt t))
    (fun t => privateLaw .two (phaseAt t)) (fun _ => gaussianReal 0 1)
    (fun _ => gaussianReal 0 1) i

/-- Each phase may use a different metric. The variance allowance is
chosen before the block length and the transmitted messages. -/
theorem stageTail_lift (r : Rx) (k : Fin 3)
    (π : Option Phase → Measure ℝ) [∀ s, IsProbabilityMeasure (π s)]
    (obs input : SentScalar → ℝ)
    (hm : ∀ s, ∃ m : Likelihood (π s) ℝ,
      Measurable (fun x => m.score (obs x, input x)) ∧
      MemLp (fun x => m.score (obs x, input x)) 2 (physicalLaw s) ∧
      (∫ x, m.score (obs x, input x) ∂physicalLaw s) = scoreMean r k s) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ n, HasMargins n →
      StageTail (scheduledLaw n) (Measure.pi (fun i : Fin n => π (phaseAt i)))
        (fun w i => obs (sentCoord i w)) (fun w i => input (sentCoord i w))
        (targetRate r k) (trialBound n V) := by
  choose m hm using hm
  let F (s : Option Phase) (x : SentScalar) := (m s).score (obs x, input x)
  let v (s : Option Phase) := variance (F s) (physicalLaw s)
  have hv (s : Option Phase) : 0 ≤ v s := variance_nonneg _ _
  refine ⟨∑ s, v s, Finset.sum_nonneg (fun s _ => hv s), ?_⟩
  intro n hn
  refine StageTail.of_coordinates (π := fun i : Fin n => π (phaseAt i)) hn.1 _ _
    (fun i => m (phaseAt i)) ?_ ?_ ?_ ?_
  · intro i
    exact (hm (phaseAt i)).2.1.comp_measurePreserving (scheduledCoord i)
  · exact sentStat_indep (fun t => commonLaw .one (phaseAt t))
      (fun t => privateLaw .one (phaseAt t)) (fun t => commonLaw .two (phaseAt t))
      (fun t => privateLaw .two (phaseAt t)) (fun _ => gaussianReal 0 1)
      (fun _ => gaussianReal 0 1) (fun i => F (phaseAt i)) (fun i => (hm (phaseAt i)).1)
  · refine (hn.2 r k).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    have h := scheduledCoord i
    exact (hm (phaseAt i)).2.2.symm.trans (by
      rw [← h.map_eq, integral_map h.measurable.aemeasurable
        (hm (phaseAt i)).1.aestronglyMeasurable])
  · calc
      _ ≤ ∑ _i : Fin n, ∑ s, v s := by
        apply Finset.sum_le_sum
        intro i _
        exact ((scheduledCoord i).variance_fun_comp
          (hm (phaseAt i)).1.aemeasurable).trans_le
            (Finset.single_le_sum (f := v) (fun s _ => hv s) (Finset.mem_univ (phaseAt i)))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end
end Noiseberg.Coding
