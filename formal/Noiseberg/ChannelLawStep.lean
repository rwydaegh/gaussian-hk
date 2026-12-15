import Noiseberg.ChannelLawSlots
import Mathlib.Probability.Independence.Basic

/-! Removing the current received layer leaves exactly the next residual. -/
namespace Noiseberg.States

open MeasureTheory ProbabilityTheory

theorem stage_sum_sub (u : Fin 5 → ℝ) (i : Fin 5) :
    (∑ j ∈ stageSlots i.val, u j) - u i = ∑ j ∈ stageSlots (i.val + 1), u j := by
  have he : stageSlots i.val = insert i (stageSlots (i.val + 1)) := by
    ext j
    simp only [stageSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]
    omega
  rw [he, Finset.sum_insert (by simp [stageSlots]), add_sub_cancel_left]

theorem stage_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Fin 5 → Ω → ℝ} (hi : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ) (i : Fin 5) :
    IndepFun (X i) (fun ω => ∑ j ∈ stageSlots (i.val + 1), X j ω) μ := by
  have h : i ∉ stageSlots (i.val + 1) := by simp [stageSlots]
  rw [show (fun ω => ∑ j ∈ stageSlots (i.val + 1), X j ω) =
      ∑ j ∈ stageSlots (i.val + 1), X j from funext fun _ => (Finset.sum_apply ..).symm]
  exact (hi.indepFun_finsetSum_of_notMem₀ hm h).symm

end Noiseberg.States
