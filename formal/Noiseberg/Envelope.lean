import Noiseberg.PrivateSquare

/-! Scalar bounds for the private logarithms on the two Gaussian axes. -/
namespace Noiseberg

open Real

noncomputable def privateB (x h b η : ℝ) : ℝ :=
  b * log (2 * (1 - h)) + η * log (2 + (x - 2) * h)

noncomputable def privateH (x b η : ℝ) : ℝ :=
  b * log (2 * b * x / ((b + η) * (x - 2))) + η * log (η * x / (b + η))

theorem privateB_recip {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ 1 / (w + 2) ∧ 1 / (w + 2) ≤ 1 / 2 :=
  ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

private lemma arg_pos {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) (hh' : h ≤ 1/2) :
    0 < 2 + (x - 2) * h := by
  linarith only [mul_nonneg hx hh, hh']

/-- Compare both logarithms with tangents at arbitrary positive arguments. -/
private lemma tangent_pair {x h b η U V : ℝ}
    (hx : 0 ≤ x) (hh : 0 ≤ h) (hh' : h ≤ 1/2) (hb : 0 ≤ b) (hη : 0 ≤ η)
    (hU : 0 < U) (hV : 0 < V)
    (hs : b * (2 * (1 - h) / U - 1) + η * ((2 + (x - 2) * h) / V - 1) ≤ 0) :
    privateB x h b η ≤ b * log U + η * log V := by
  have ha : 0 < 2 * (1 - h) := by linarith
  have hc := arg_pos hx hh hh'
  have hu := log_le_sub_one_of_pos (div_pos ha hU)
  have hv := log_le_sub_one_of_pos (div_pos hc hV)
  rw [log_div ha.ne' hU.ne'] at hu
  rw [log_div hc.ne' hV.ne'] at hv
  unfold privateB
  linarith only [hs, mul_le_mul_of_nonneg_left hu hb, mul_le_mul_of_nonneg_left hv hη]

/-- At the two arguments in H the weighted tangent increments cancel.
This also covers the case where the formal optimizing h is negative. -/
theorem privateB_le_H {x h b η : ℝ}
    (hx : 2 < x) (hh : 0 ≤ h) (hh' : h ≤ 1/2) (hb : 0 < b) (hη : 0 < η) :
    privateB x h b η ≤ privateH x b η := by
  have hx₀ : 0 < x := by linarith
  have hx₂ := sub_pos.mpr hx
  unfold privateH
  apply tangent_pair hx₀.le hh hh' hb.le hη.le (by positivity) (by positivity)
  apply le_of_eq
  field_simp
  ring

/-- Below the cutoff, the weighted sum of private logarithms decreases as h increases.
In particular, the smallest feasible h gives the cap. -/
theorem privateB_cap {x k h₀ h b η : ℝ}
    (hx : 0 ≤ x) (hxk : x ≤ k) (hh₀ : 0 ≤ h₀) (h₀h : h₀ ≤ h) (hh' : h ≤ 1/2)
    (hb : 0 ≤ b) (hη : 0 ≤ η) (hcut : η * (k - 2) ≤ 2 * b) :
    privateB x h b η ≤ privateB x h₀ b η := by
  have h₀' := h₀h.trans hh'
  have hden : 0 < 1 - h₀ := by linarith
  have hV := arg_pos hx hh₀ h₀'
  have hs : η * (x - 2) * (1 - h₀) ≤ b * (2 + (x - 2) * h₀) := by
    rcases le_total x 2 with hx' | hx'
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hη (sub_nonpos.mpr hx')) hden.le) (mul_nonneg hb hV.le)
    · have h₁ := (mul_le_mul_of_nonneg_left (sub_le_sub_right hxk 2) hη).trans hcut
      linarith only [h₁, mul_nonneg (mul_nonneg (add_nonneg hb hη) (sub_nonneg.mpr hx')) hh₀]
  unfold privateB
  apply tangent_pair hx (hh₀.trans h₀h) hh' hb hη (by positivity) hV
  have hV' : 0 < 2 + h₀ * (x - 2) := by rwa [mul_comm h₀]
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr h₀h) (sub_nonneg.mpr hs)]

theorem privateB_cap_power {x k w y b η : ℝ}
    (hx : 0 ≤ x) (hxk : x ≤ k) (hw : 0 ≤ w) (hwy : w ≤ y)
    (hb : 0 ≤ b) (hη : 0 ≤ η) (hcut : η * (k - 2) ≤ 2 * b) :
    privateB x (1 / (w + 2)) b η ≤ privateB x (1 / (y + 2)) b η :=
  privateB_cap hx hxk (privateB_recip (hw.trans hwy)).1
    (one_div_le_one_div_of_le (by positivity) (by linarith)) (privateB_recip hw).2 hb hη hcut

/-- On R the same argument at h₀ = 0 gives a constant upper bound. -/
theorem privateB_zero_cap {x k h b η : ℝ}
    (hx : 0 ≤ x) (hxk : x ≤ k) (hh : 0 ≤ h) (hh' : h ≤ 1/2)
    (hb : 0 ≤ b) (hη : 0 ≤ η) (hcut : η * (k - 2) ≤ 2 * b) :
    privateB x h b η ≤ (b + η) * log 2 := by
  refine (privateB_cap hx hxk le_rfl hh hh' hb hη hcut).trans ?_
  simp only [privateB, sub_zero, mul_one, mul_zero, add_zero, add_mul, le_refl]

/-- Below the R cutoff, increase x to k, then use the certified gap
between H(k) and the intercept of the affine bound at r. -/
theorem privateB_small {x k r h b η d : ℝ}
    (hx : 0 ≤ x) (hxk : x ≤ k) (hk : 2 < k) (hh : 0 ≤ h) (hh' : h ≤ 1/2)
    (hb : 0 < b) (hη : 0 < η) (hd : 0 ≤ d)
    (hgap : privateH k b η ≤ privateH r b η - r * d) :
    privateB x h b η ≤ privateH r b η + d * (x - r) := by
  calc
    _ ≤ privateB k h b η := by
      unfold privateB
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (log_le_log (arg_pos hx hh hh')
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub_right hxk 2) hh))) hη.le)
    _ ≤ privateH k b η := privateB_le_H hk hh hh' hb hη
    _ ≤ _ := by linarith only [hgap, mul_nonneg hd hx]

/-- The constants in the log arguments cancel when comparing two values of H. -/
theorem privateH_sub {x r b η : ℝ} (hx : 2 < x) (hr : 2 < r) (hb : 0 < b) (hη : 0 < η) :
    privateH x b η - privateH r b η =
      b * log (x * (r - 2) / (r * (x - 2))) + η * log (x / r) := by
  have hx₀ : 0 < x := by linarith
  have hr₀ : 0 < r := by linarith
  have hx₂ := sub_pos.mpr hx
  have hr₂ := sub_pos.mpr hr
  have h₁ : x * (r - 2) / (r * (x - 2)) =
      (2 * b * x / ((b + η) * (x - 2))) / (2 * b * r / ((b + η) * (r - 2))) := by
    field_simp
  have h₂ : x / r = (η * x / (b + η)) / (η * r / (b + η)) := by field_simp
  unfold privateH
  rw [h₁, h₂, log_div (show 2 * b * x / ((b + η) * (x - 2)) ≠ 0 by positivity)
    (by positivity), log_div (show η * x / (b + η) ≠ 0 by positivity) (by positivity)]
  ring

/-- Express either private axis in scalar coordinates, with x the total
power of the common-only sender and w the other sender's private power. -/
theorem privateScore_axis_eq {x y w a b η : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) :
    privateScore y x w 0 a b η = a * log (1 + y + x / 2) + b * log (1 + x + y / 2) +
      η * log (1 + y / 2) + privateB x (1 / (w + 2)) b η := by
  have hw₁ : 0 < 1 + w / 2 := by positivity
  have hw₂ : 0 < w + 2 := by positivity
  have h₁ : (1 + w) / (1 + w / 2) = 2 * (1 - 1 / (w + 2)) := by
    field_simp
    ring
  have h₂ : (1 + w + x / 2) * (1 + y / 2) / (1 + w / 2) =
      (1 + y / 2) * (2 + (x - 2) * (1 / (w + 2))) := by
    field_simp
    ring
  have hpos := arg_pos hx (privateB_recip hw).1 (privateB_recip hw).2
  simp only [privateScore, privateB, zero_div, add_zero, div_one, mul_one, log_one]
  rw [h₁, h₂, log_mul (by positivity) hpos.ne']
  ring

end Noiseberg
