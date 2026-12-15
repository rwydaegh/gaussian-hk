import Noiseberg.States
import Noiseberg.InputLawFactor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! The four receiver slots and the independent final noise slot. -/
namespace Noiseberg.States

def stageLayer (s : Phase) (r : Rx) : Fin 5 → ℚ × ℚ
  | 0 => common s r
  | 1 => cross (common s (other r))
  | 2 => privateLayer s r
  | 3 => cross (privateLayer s (other r))
  | 4 => (1, 0)

def stageSlots (k : ℕ) : Finset (Fin 5) := Finset.univ.filter fun i => k ≤ i.val

theorem stageLayer_mem (s : Phase) (r : Rx) (i : Fin 5) :
    stageLayer s r i ∈ levels s r ∨ stageLayer s r i = (1, 0) := by
  fin_cases i <;> simp [stageLayer, levels]

theorem stageVar_eq (s : Phase) (r : Rx) (k : ℕ) (hk : k ≤ 3) :
    (outputVar s r k : ℝ) = ∑ i ∈ stageSlots k, ((stageLayer s r i).1 : ℝ) := by
  rw [outputVar_eq, ← Rat.cast_sum]
  apply congrArg Rat.cast
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [stageSlots, Finset.sum_filter, Fin.sum_univ_succ, stageLayer, levels] <;> ring

private lemma filter_factors (ts : List (ℚ × ℚ)) (V t : ℝ) :
    ((ts.filter (fun c => c.1 != 0)).map (fun c =>
      inputFactor c.2 (((c.1 : ℝ) / V)^2 * t^4))).prod =
    (ts.map (fun c => inputFactor c.2 (((c.1 : ℝ) / V)^2 * t^4))).prod := by
  induction ts with
  | nil => rfl
  | cons c ts ih =>
    by_cases h : c.1 = 0 <;> simp [h, ih]

theorem stageProduct_eq (s : Phase) (r : Rx) (k : ℕ) (hk : k ≤ 3) (t : ℝ) :
    ((terms s r k).map (fun c =>
      inputFactor c.2 (((c.1 : ℝ) / (outputVar s r k : ℝ))^2 * t^4))).prod =
    ∏ i ∈ stageSlots k, inputFactor (stageLayer s r i).2
      ((((stageLayer s r i).1 : ℝ) / (outputVar s r k : ℝ))^2 * t^4) := by
  rw [terms, filter_factors]
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [stageSlots, Finset.prod_filter, Fin.prod_univ_succ, stageLayer, levels]

end Noiseberg.States
