import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A polynomial enclosure for twice the relative entropy integrand. -/
namespace Noiseberg

noncomputable section

/-- Terms of degrees two through seven. The missing linear term integrates
to zero when the density ratio is normalized. -/
def entropyPoly7 (h : ℝ) : ℝ :=
  h ^ 2 - h ^ 3 / 3 + h ^ 4 / 6 - h ^ 5 / 10 + h ^ 6 / 15 - h ^ 7 / 21

private def entropyError (h : ℝ) : ℝ :=
  2 * (1 + h) * Real.log (1 + h) - 2 * h - entropyPoly7 h

private def entropySlope (h : ℝ) : ℝ :=
  2 * Real.log (1 + h) -
    2 * (h - h ^ 2 / 2 + h ^ 3 / 3 - h ^ 4 / 4 + h ^ 5 / 5 - h ^ 6 / 6)

private lemma entropyError_deriv {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt entropyError (entropySlope x) x := by
  have t := (hasDerivAt_id' x).const_add 1
  have a := (hasDerivAt_pow 2 x).sub ((hasDerivAt_pow 3 x).div_const 3)
  have b := (a.add ((hasDerivAt_pow 4 x).div_const 6)).sub ((hasDerivAt_pow 5 x).div_const 10)
  have p := (b.add ((hasDerivAt_pow 6 x).div_const 15)).sub ((hasDerivAt_pow 7 x).div_const 21)
  have e := ((t.const_mul 2).mul (t.log hx.ne')).sub ((hasDerivAt_id' x).const_mul 2)
  convert e.sub p using 1 <;> try rfl
  unfold entropySlope
  norm_num
  field_simp
  ring

private lemma entropySlope_deriv {x : ℝ} (hx : 0 < 1 + x) :
    HasDerivAt entropySlope (2 * x ^ 6 / (1 + x)) x := by
  have t := (hasDerivAt_id' x).const_add 1
  have a := (hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2)
  have b := (a.add ((hasDerivAt_pow 3 x).div_const 3)).sub ((hasDerivAt_pow 4 x).div_const 4)
  have p := (b.add ((hasDerivAt_pow 5 x).div_const 5)).sub ((hasDerivAt_pow 6 x).div_const 6)
  convert ((t.log hx.ne').const_mul 2).sub (p.const_mul 2) using 1 <;> try rfl
  norm_num
  field_simp
  ring

/-- A function with nonnegative second derivative and a stationary zero at
the origin is nonnegative on the whole half-line containing that point. -/
private lemma nonneg_of_stationary_zero {a h : ℝ} (ha : a ≤ 0) (hh : a ≤ h)
    {f g k : ℝ → ℝ} (hf : ∀ x, a ≤ x → HasDerivAt f (g x) x)
    (hg : ∀ x, a ≤ x → HasDerivAt g (k x) x) (hk : ∀ x, a ≤ x → 0 ≤ k x)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) : 0 ≤ f h := by
  have mono : MonotoneOn g (Set.Ici a) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := k) (convex_Ici a)
    · exact fun x hx => (hg x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hg x (interior_subset hx)).hasDerivWithinAt
    · exact fun x hx => hk x (interior_subset hx)
  rcases lt_trichotomy 0 h with pos | eq | neg
  · obtain ⟨x, hx, slope⟩ := exists_hasDerivAt_eq_slope f g pos
      (fun t ht => (hf t (ha.trans ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => hf t (ha.trans ht.1.le))
    have hsign := mono ha (ha.trans hx.1.le) hx.1.le
    rw [hg0, slope, hf0, sub_zero, sub_zero] at hsign
    simpa only [zero_mul] using (le_div_iff₀ pos).mp hsign
  · exact (eq ▸ hf0.ge : 0 ≤ f h)
  · obtain ⟨x, hx, slope⟩ := exists_hasDerivAt_eq_slope f g neg
      (fun t ht => (hf t (hh.trans ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => hf t (hh.trans ht.1.le))
    have hsign := mono (hh.trans hx.1.le) ha hx.2.le
    rw [hg0, slope, hf0] at hsign
    simpa only [zero_mul, sub_nonpos] using (div_le_iff₀ (sub_pos.mpr neg)).mp hsign

/-- Pointwise enclosure valid for every positive floor `m ≤ 1` on the
density ratio `1 + h`. There is no upper bound on the perturbation `h`. -/
theorem entropyTaylor7 {m h : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hh : m ≤ 1 + h) :
    0 ≤ 2 * (1 + h) * Real.log (1 + h) - 2 * h - entropyPoly7 h ∧
    2 * (1 + h) * Real.log (1 + h) - 2 * h - entropyPoly7 h ≤ h ^ 8 / (28 * m) := by
  have ha := sub_nonpos.mpr hm1
  have hh' : m - 1 ≤ h := by linarith
  have pos : ∀ x : ℝ, m - 1 ≤ x → 0 < 1 + x := by intros; linarith
  have he : entropyError 0 = 0 := by simp [entropyError, entropyPoly7]
  have hs : entropySlope 0 = 0 := by simp [entropySlope]
  change 0 ≤ entropyError h ∧ entropyError h ≤ h ^ 8 / (28 * m)
  constructor
  · exact nonneg_of_stationary_zero ha hh' (g := entropySlope)
      (k := fun x => 2 * x ^ 6 / (1 + x))
      (fun x hx => entropyError_deriv (pos x hx))
      (fun x hx => entropySlope_deriv (pos x hx))
      (fun x hx => div_nonneg (by positivity) (pos x hx).le) he hs
  · apply sub_nonneg.mp
    apply nonneg_of_stationary_zero ha hh'
      (f := fun x => x ^ 8 / (28 * m) - entropyError x)
      (g := fun x => 8 * x ^ 7 / (28 * m) - entropySlope x)
      (k := fun x => 2 * x ^ 6 / m - 2 * x ^ 6 / (1 + x))
    · intro x hx
      convert ((hasDerivAt_pow 8 x).div_const (28 * m)).sub
        (entropyError_deriv (pos x hx)) using 1
    · intro x hx
      convert (((hasDerivAt_pow 7 x).const_mul 8).div_const (28 * m)).sub
        (entropySlope_deriv (pos x hx)) using 1
      norm_num
      ring
    · intro x hx
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) hm (by linarith))
    · simp [he]
    · simp [hs]

end
end Noiseberg

#print axioms Noiseberg.entropyTaylor7
