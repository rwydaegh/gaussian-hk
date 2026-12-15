import Noiseberg.Unbounded
import Noiseberg.LogRows

/-!
The base tangent and the common ceiling. Three one-sided log bounds suffice
to control the intercept. The two slopes agree as exact rational expressions.
-/

namespace Noiseberg

open Real

/-- Write the base tangent in intercept and slope form. This identity
does not require constraints on the evaluation point. -/
theorem privatePlane_affine (p q β η p₀ q₀ : ℝ) :
    let A₀ := 1 + p₀ + q₀ / 2
    let N₀ := 1 + p₀ / 2 + q₀
    let V₀ := (1 + p₀) / (1 + p₀ / 2)
    let πp := (1 + η) / A₀ + β / (2 * N₀) + β * (1 / ((1 + p₀) * (2 + p₀)))
    let πq := (1 + η) / (2 * A₀) + β / N₀
    privatePlane p q β η p₀ q₀ =
      (1 + η) * log A₀ + β * (log N₀ + log V₀) - πp * p₀ - πq * q₀ +
        πp * p + πq * q := by
  dsimp only [privatePlane]
  simp only [div_mul_eq_div_div]
  ring

theorem quadPP_pos : 0 < quadPP := by
  unfold quadPP quadA0 quadN0 quadBeta quadEta quadP0 quadQ0
  positivity

theorem quadPQ_pos : 0 < quadPQ := by
  unfold quadPQ quadA0 quadN0 quadBeta quadEta quadP0 quadQ0
  positivity

/-- All fixed hypotheses needed in the unbounded private-square reduction. -/
theorem quad_square_parameters :
    1 + quadP0 / 2 + quadQ0 ≤ 1 + 2000000 ∧
    999 / 1000 ≤ quadBeta ∧ quadBeta ≤ 1 ∧ 0 ≤ quadEta ∧ quadEta ≤ 1 / 3000 ∧
    500000 ≤ quadP0 ∧ 0 ≤ quadQ0 := by
  norm_num [quadP0, quadQ0, quadBeta, quadEta]

/-- Insert the three upper log endpoints. All remaining arithmetic is rational. -/
theorem base_intercept_of_logs
    (hA : log quadA0 ≤ 1315243545314994568538122 / 10^23)
    (hN : log quadN0 ≤ 1247750175574423560666643 / 10^23)
    (hV : log quadV0 ≤ 69314522784807323222797 / 10^23) :
    (1 + quadEta) * log quadA0 + quadBeta * (log quadN0 + log quadV0) -
      quadPP * quadP0 - quadPQ * quadQ0 ≤ quadGoal := by
  have h := add_le_add
    (mul_le_mul_of_nonneg_left hA (by norm_num [quadEta] : 0 ≤ 1 + quadEta))
    (mul_le_mul_of_nonneg_left (add_le_add hN hV) (by norm_num [quadBeta] : 0 ≤ quadBeta))
  refine (sub_le_sub (sub_le_sub h (le_refl (quadPP * quadP0))) (le_refl (quadPQ * quadQ0))).trans ?_
  norm_num [quadGoal, gaussianCeiling, quadPP, quadPQ, quadA0, quadN0,
    quadP0, quadQ0, quadBeta, quadEta]

theorem base_plane_eq (p q : ℝ) :
    privatePlane p q quadBeta quadEta quadP0 quadQ0 =
      (1 + quadEta) * log quadA0 + quadBeta * (log quadN0 + log quadV0) -
        quadPP * quadP0 - quadPQ * quadQ0 + quadPP * p + quadPQ * q := by
  have hN : 1 + quadP0 / 2 + quadQ0 = quadN0 := by unfold quadN0; ring
  have hV : (1 + quadP0) / (1 + quadP0 / 2) = quadV0 := by norm_num [quadV0, quadP0]
  have h := privatePlane_affine p q quadBeta quadEta quadP0 quadQ0
  dsimp only at h
  rw [hN, hV] at h
  unfold quadPP quadPQ quadA0
  rw [add_comm quadP0 1, add_comm quadP0 2]
  exact h

/-- The ceiling dominates the base plane everywhere. Only its intercept
has changed, so the comparison also holds outside the nonnegative cone. -/
theorem base_le (p q : ℝ) :
    privatePlane p q quadBeta quadEta quadP0 quadQ0 ≤ quadGoal + quadPP * p + quadPQ * q := by
  rw [base_plane_eq]
  exact add_le_add (add_le_add (base_intercept_of_logs logA0_le logN0_le logV0_le)
    le_rfl) le_rfl

/-- At these fixed parameters, proving the ceiling on the two private axes
suffices for arbitrary feasible splits at each pair of total powers. -/
theorem quad_reduce {p q u v : ℝ}
    (hu : 0 ≤ u) (hup : u ≤ p) (hv : 0 ≤ v) (hvq : v ≤ q)
    (h₁ : privateScore p q u 0 1 quadBeta quadEta ≤ quadGoal + quadPP * p + quadPQ * q)
    (h₂ : privateScore p q 0 v 1 quadBeta quadEta ≤ quadGoal + quadPP * p + quadPQ * q) :
    privateScore p q u v 1 quadBeta quadEta ≤ quadGoal + quadPP * p + quadPQ * q := by
  obtain ⟨hN, hβ, hβ', hη, hη', hp₀, hq₀⟩ := quad_square_parameters
  exact privateScore_reduce_unbounded hu hup hv hvq hN hβ hβ' hη hη' hp₀ hq₀ (base_le p q) h₁ h₂

end Noiseberg
