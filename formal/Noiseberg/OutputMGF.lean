import Noiseberg.HeCoeff
import Noiseberg.OutputStats

/-! The standardized output density has exactly the product MGF of the
remaining layers, including the duplicate row and all Gaussian outputs. -/
namespace Noiseberg.States

open MeasureTheory ProbabilityTheory Real HeCoeff

private lemma exp_hermite_sum (a b c d t : ℝ) :
    (∫ x, (1 + a * he 4 x + b * he 8 x + c * he 12 x + d * he 16 x) *
      exp (t*x) ∂gaussianReal 0 1) =
      exp (t^2/2) * (1 + a*t^4 + b*t^8 + c*t^12 + d*t^16) := by
  have h₀ := he_mgf_integrable 0 t
  have h₄ := (he_mgf_integrable 4 t).const_mul a
  have h₈ := (he_mgf_integrable 8 t).const_mul b
  have h₁₂ := (he_mgf_integrable 12 t).const_mul c
  have h₁₆ := (he_mgf_integrable 16 t).const_mul d
  calc
    _ = ∫ x, exp (t*x) * he 0 x + a * (exp (t*x) * he 4 x) + b * (exp (t*x) * he 8 x) +
        c * (exp (t*x) * he 12 x) + d * (exp (t*x) * he 16 x) ∂gaussianReal 0 1 := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [he_zero]
      ring
    _ = _ := by
      rw [integral_add (((h₀.fun_add h₄).fun_add h₈).fun_add h₁₂) h₁₆,
        integral_add ((h₀.fun_add h₄).fun_add h₈) h₁₂, integral_add (h₀.fun_add h₄) h₈,
        integral_add h₀ h₄, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, he_mgf, he_mgf, he_mgf, he_mgf, he_mgf]
      ring

private lemma dense_mgf (s : Phase) (r : Rx) (i j : ℕ) (h : rowIndex s r i = some j)
    (t : ℝ) : mgf id (outputLaw s r i) t =
      exp (t^2/2) * (1 + (g r j 1 : ℝ) * t^4 + (g r j 2 : ℝ) * t^8 +
        (g r j 3 : ℝ) * t^12 + (g r j 4 : ℝ) * t^16) := by
  change (∫ x, exp (t*x) ∂outputLaw s r i) = _
  rw [integral_outputLaw _ _ _ _ (measurable_const_mul t).exp]
  simp only [outputPoly, h, dense_eq r j (rowIndex_le h)]
  exact exp_hermite_sum _ _ _ _ t

private lemma gaussian_terms (s : Phase) (r : Rx) (i : ℕ) (hi : i ≤ 3)
    (h : rowIndex s r i = none) {c : ℚ × ℚ} (hc : c ∈ terms s r i) : c.2 = 0 := by
  have hm := List.mem_of_mem_drop (List.mem_filter.mp hc).1
  cases s with
  | base | R =>
    simp only [levels, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> cases r <;> rfl
  | E =>
    have h₃ : i = 3 := by
      by_contra hn
      have h₂ : i ≤ 2 := by omega
      simp [rowIndex, h₂] at h
    subst i
    have hr : r = .one := by cases r <;> simp [rowIndex] at h ⊢
    subst r
    rw [show terms .E .one 3 = [] by decide +kernel] at hc
    exact (List.not_mem_nil hc).elim

/-- At every decoding step the normalization uses the variance of the
remaining signal plus noise. Its nonlinear MGF factor is a finite product. -/
theorem outputLaw_mgf (s : Phase) (r : Rx) (i : ℕ) (hi : i ≤ 3) (t : ℝ) :
    mgf id (outputLaw s r i) t = exp (t^2/2) * ((terms s r i).map (fun c =>
      inputFactor c.2 (((c.1 : ℝ) / (outputVar s r i : ℝ))^2 * t^4))).prod := by
  cases h : rowIndex s r i with
  | none =>
    have hν : outputLaw s r i = gaussianReal 0 1 := by simp [outputLaw, outputPoly, h]
    rw [hν, mgf_id_gaussianReal, List.prod_eq_one]
    · simp
    · intro z hz
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
      rw [gaussian_terms s r i hi h hc, inputFactor_gaussian]
  | some j =>
    rw [dense_mgf s r i j h t]
    apply congrArg (exp (t^2/2) * ·)
    symm
    by_cases hs : s = .E
    · subst s
      by_cases hi' : i ≤ 2
      · simp [rowIndex, hi'] at h
        subst j
        exact product_eq r i hi' t
      · have : i = 3 := by omega
        subst i
        cases r <;> simp [rowIndex] at h
        subst j
        exact product_eq_three t
    · simp [rowIndex, hs] at h

end Noiseberg.States

#print axioms Noiseberg.States.outputLaw_mgf
