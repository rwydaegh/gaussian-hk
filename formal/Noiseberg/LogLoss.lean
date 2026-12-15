import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Quadratic lower bound for the loss to a logarithmic tangent. -/
namespace Noiseberg

noncomputable section

private def remLog (x : ℝ) := (x - 1) * (x + 5) / (2 * (1 + 2*x)) - Real.log x

private def slope (x : ℝ) := (x - 1)^3 / (x * (2*x+1)^2)

private lemma remDeriv {x : ℝ} (hx : 0 < x) : HasDerivAt remLog (slope x) x := by
  have id' := hasDerivAt_id' x
  have hd := ((id'.sub_const 1).mul (id'.add_const 5)).div
    (((id'.const_mul 2).const_add 1).const_mul 2) (by dsimp; positivity)
  convert hd.sub (Real.hasDerivAt_log hx.ne') using 1 <;> try rfl
  unfold slope
  dsimp
  field_simp
  ring

theorem logLoss {x : ℝ} (hx : 0 < x) :
    3 * (x-1)^2 / (2*(1+2*x)) ≤ x - 1 - Real.log x := by
  have hc : ∀ t : ℝ, 0 < t → ContinuousAt remLog t :=
    fun _ ht => (remDeriv ht).continuousAt
  have h : remLog 1 ≤ remLog x := by
    rcases le_total 1 x with h | h
    · have hmono : MonotoneOn remLog (Set.Ici 1) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := slope) (convex_Ici 1)
        · exact fun t ht => (hc t (lt_of_lt_of_le zero_lt_one ht)).continuousWithinAt
        · exact fun t ht => (remDeriv (lt_of_lt_of_le zero_lt_one
            (Set.mem_Ici.mp (interior_subset ht)))).hasDerivWithinAt
        · intro t ht
          have ht1 := Set.mem_Ici.mp (interior_subset ht)
          have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
          exact div_nonneg (pow_nonneg (sub_nonneg.mpr ht1) _) (by positivity)
      exact hmono (Set.mem_Ici.mpr le_rfl) h h
    · have hanti : AntitoneOn remLog (Set.Ioc 0 1) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := slope) (convex_Ioc 0 1)
        · exact fun t ht => (hc t ht.1).continuousWithinAt
        · exact fun t ht => (remDeriv (Set.mem_Ioc.mp (interior_subset ht)).1).hasDerivWithinAt
        · intro t ht
          obtain ⟨ht0, ht1⟩ := Set.mem_Ioc.mp (interior_subset ht)
          apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
          rw [show (3:ℕ) = 2+1 from rfl, pow_succ]
          exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr ht1)
      exact hanti ⟨hx,h⟩ ⟨zero_lt_one, le_rfl⟩ h
  simp only [remLog, sub_self, zero_mul, zero_div, Real.log_one] at h
  have hden : 0 < 2*(1+2*x) := by positivity
  field_simp at h ⊢
  linarith

end
end Noiseberg

namespace Noiseberg

/-- Remainder of the optimized private logarithms about the contact at r.
The constants independent of x cancel before applying this inequality. -/
theorem privateRemainder {x r b η : ℝ} (hx : 2 < x) (hr : 2 < r)
    (hb : 0 ≤ b) (he : 0 ≤ η) :
    b * Real.log (x * (r - 2) / (r * (x - 2))) + η * Real.log (x / r) -
      (η / r - 2*b / (r * (r-2))) * (x-r) ≤
    (x-r)^2 * (2*b / (r*(r-2)*(x-2)) - 3*η / (2*r*(r+2*x))) := by
  have hx0 : 0 < x := by linarith
  have hr0 : 0 < r := by linarith
  have hx2 := sub_pos.mpr hx
  have hr2 := sub_pos.mpr hr
  have h₁ := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < x * (r - 2) / (r * (x - 2)) by positivity)) hb
  have h₂ := mul_le_mul_of_nonneg_left
    (logLoss (show 0 < x / r by positivity)) he
  have first : b * Real.log (x * (r - 2) / (r * (x - 2))) +
      2*b / (r*(r-2)) * (x-r) ≤ (x-r)^2 * (2*b / (r*(r-2)*(x-2))) := by
    refine le_trans (add_le_add_left h₁ _) ?_
    apply le_of_eq
    field_simp
    ring
  have second : η * Real.log (x / r) - η/r * (x-r) ≤
      -( (x-r)^2 * (3*η / (2*r*(r+2*x)))) := by
    have eq : η * (3 * (x/r-1)^2 / (2*(1+2*(x/r)))) =
        (x-r)^2 * (3*η / (2*r*(r+2*x))) := by
      field_simp
    rw [eq] at h₂
    have eq' : η/r * (x-r) = η * (x/r-1) := by field_simp
    rw [eq']
    linarith only [h₂]
  linarith only [first, second]

end Noiseberg
