import Noiseberg.LogLoss

/-! Lower bound on the weighted loss of the two output logarithms to their tangents. -/
namespace Noiseberg

private lemma lossMonotone {s t V M : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hV : 0 < V) (hM : 0 ≤ M) :
    s^2 / (2 * (V + M * s)) ≤ t^2 / (2 * (V + M * t)) := by
  have ht := hs.trans hst
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_nonneg (sub_nonneg.mpr hst)
    (show 0 ≤ V * (s + t) + M * s * t by positivity)]

private lemma twoCauchy {c d p q : ℝ} (u v : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hp : 0 < p) (hq : 0 < q) :
    (c*u + d*v)^2 / (2 * (c^2*p + d^2*q)) ≤ u^2/(2*p) + v^2/(2*q) := by
  have hw : 0 < c^2*p + d^2*q := by positivity
  field_simp
  linarith only [sq_nonneg (c*p*v - d*q*u)]

private lemma lossDenom {a c M : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hm : c/a ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    c^2 * ((1+t)/a) ≤ c^2/a + M * (c*t) := by
  calc
    _ = c^2/a + c/a * (c*t) := by field_simp
    _ ≤ _ := by gcongr

private lemma singleLoss {z a : ℝ} (hz : 0 < z) (ha : 0 < a) :
    |z-1|^2 / (2*((1+|z-1|)/a)) ≤ a * (z - 1 - Real.log z) := by
  rw [sq_abs]
  calc
    _ = a * (3*(z-1)^2 / (2*(3*(1+|z-1|)))) := by field_simp
    _ ≤ a * (3*(z-1)^2 / (2*(1+2*z))) := by
      apply mul_le_mul_of_nonneg_left _ ha.le
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith only [le_abs_self (z-1), abs_nonneg (z-1)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (logLoss hz) ha.le

/-- The two axes enter through the same linear relation between output displacements.
The bounds on the contact outputs are the three rational tests in direct/check.py. -/
theorem outputLoss {a b J L J₀ L₀ x r V M : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hJ : 0 < J) (hL : 0 < L)
    (hJ₀ : 0 < J₀) (hL₀ : 0 < L₀) (hV : 0 < V) (hM : 0 ≤ M)
    (hvar : (2 * J₀ / 3)^2 / a + (4 * L₀ / 3)^2 / b ≤ V)
    (hJm : (2 * J₀ / 3) / a ≤ M) (hLm : (4 * L₀ / 3) / b ≤ M)
    (hdisp : 3 * (x-r) = 4 * (L-L₀) - 2 * (J-J₀)) :
    (x-r)^2 / (2 * (V + M * |x-r|)) ≤
      a * (J/J₀ - 1 - Real.log (J/J₀)) + b * (L/L₀ - 1 - Real.log (L/L₀)) := by
  let c := 2 * J₀ / 3
  let d := 4 * L₀ / 3
  let t := |J/J₀ - 1|
  let u := |L/L₀ - 1|
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < d := by unfold d; positivity
  have ht : 0 ≤ t := abs_nonneg _
  have hu : 0 ≤ u := abs_nonneg _
  have hR : |x-r| ≤ c*t + d*u := by
    have eq : x-r = d*(L/L₀-1) - c*(J/J₀-1) := by
      calc
        _ = (4*(L-L₀) - 2*(J-J₀))/3 := by linarith only [hdisp]
        _ = _ := by unfold c d; field_simp
    rw [eq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hd, abs_of_pos hc, add_comm]
  have hden : c^2 * ((1+t)/a) + d^2 * ((1+u)/b) ≤ V + M * (c*t + d*u) := by
    have h₁ := lossDenom ha hc hJm ht
    have h₂ := lossDenom hb hd hLm hu
    change c^2 / a + d^2 / b ≤ V at hvar
    linarith only [h₁, h₂, hvar]
  calc
    _ = |x-r|^2 / (2 * (V + M * |x-r|)) := by rw [sq_abs]
    _ ≤ (c*t + d*u)^2 / (2 * (V + M * (c*t + d*u))) :=
      lossMonotone (abs_nonneg _) hR hV hM
    _ ≤ (c*t + d*u)^2 / (2 * (c^2 * ((1+t)/a) + d^2 * ((1+u)/b))) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hden (by norm_num))
    _ ≤ t^2 / (2*((1+t)/a)) + u^2 / (2*((1+u)/b)) :=
      twoCauchy t u hc hd (by positivity) (by positivity)
    _ ≤ _ := add_le_add (singleLoss (div_pos hJ hJ₀) ha)
        (singleLoss (div_pos hL hL₀) hb)

/-- Above the cutoff, the larger affine denominator is convenient for clearing
the rational curvature bound. This holds also at x = r. -/
theorem outputLossCutoff {a b J L J₀ L₀ x r V M k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hJ : 0 < J) (hL : 0 < L)
    (hJ₀ : 0 < J₀) (hL₀ : 0 < L₀) (hV : 0 < V) (hM : 0 ≤ M)
    (hvar : (2 * J₀ / 3)^2 / a + (4 * L₀ / 3)^2 / b ≤ V)
    (hJm : (2 * J₀ / 3) / a ≤ M) (hLm : (4 * L₀ / 3) / b ≤ M)
    (hdisp : 3 * (x-r) = 4 * (L-L₀) - 2 * (J-J₀)) (hkx : k ≤ x) (hkr : k ≤ r) :
    (x-r)^2 / (2 * (V + M * (x+r-2*k))) ≤
      a * (J/J₀ - 1 - Real.log (J/J₀)) + b * (L/L₀ - 1 - Real.log (L/L₀)) := by
  refine le_trans ?_ (outputLoss ha hb hJ hL hJ₀ hL₀ hV hM hvar hJm hLm hdisp)
  have he : |x-r| ≤ x+r-2*k := abs_le.mpr ⟨by linarith, by linarith⟩
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  gcongr

end Noiseberg
