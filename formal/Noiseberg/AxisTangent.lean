import Noiseberg.OutputLoss
import Noiseberg.Quadratic
import Noiseberg.Envelope

/-! A common axis certificate for either assignment of the users. -/
namespace Noiseberg

open Real
noncomputable section

def axisJ (x y : ℝ) : ℝ := 1 + y + x / 2

def axisLevel (x y a b η : ℝ) : ℝ :=
  a * log (axisJ x y) + b * log (axisJ y x) + η * log (1 + y / 2)

def axisDH (b η r : ℝ) : ℝ := η / r - 2*b / (r*(r-2))

def axisTX (a b η r s : ℝ) : ℝ :=
  a / (2 * axisJ r s) + b / axisJ s r + axisDH b η r

def axisTY (a b η r s : ℝ) : ℝ :=
  a / axisJ r s + b / (2 * axisJ s r) + η / (s+2)

/-- Fixed tests at the shifted contact. Only the intercept test contains logarithms. -/
structure AxisChecks (a b η r s k V M px py I : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hη : 0 < η
  hk : 2 < k
  hr : k ≤ r
  hs : 0 ≤ s
  hV : 0 < V
  hM : 0 ≤ M
  hvar : (2 * axisJ r s / 3)^2 / a + (4 * axisJ s r / 3)^2 / b ≤ V
  hJm : (2 * axisJ r s / 3) / a ≤ M
  hLm : (4 * axisJ s r / 3) / b ≤ M
  quad : QuadraticCoeffs b η r k V M
  htx : axisTX a b η r s ≤ px
  hty : axisTY a b η r s ≤ py
  intercept : axisLevel r s a b η + privateH r b η -
    axisTX a b η r s * r - axisTY a b η r s * s ≤ I

/-- At small x on the reverse axis the private tangent at h = 0 suffices. -/
structure AxisSmallChecks (a b η r s k I : ℝ) : Prop where
  cap : η * (k-2) ≤ 2*b
  slope : 0 ≤ axisDH b η r
  intercept : axisLevel r s a b η + (b + η) * log 2 -
    (axisTX a b η r s - axisDH b η r) * r - axisTY a b η r s * s ≤ I

variable {a b η r s k V M px py I x y w : ℝ}

private lemma axisJ_pos (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 < axisJ x y := by
  unfold axisJ
  positivity

private lemma axisLoss_eq (a : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    a * (axisJ x y / axisJ r s - 1 - log (axisJ x y / axisJ r s)) =
      a * log (axisJ r s) - a * log (axisJ x y) +
      a / (2 * axisJ r s) * (x-r) + a / axisJ r s * (y-s) := by
  have hJ := axisJ_pos hx hy
  have hJ₀ := axisJ_pos hr hs
  rw [log_div hJ.ne' hJ₀.ne']
  have he : a * (axisJ x y / axisJ r s - 1) =
      a / (2 * axisJ r s) * (x-r) + a / axisJ r s * (y-s) := by
    field_simp
    unfold axisJ
    ring
  linarith only [he]

private lemma axisY_tangent (hy : 0 ≤ y) (hs : 0 ≤ s) (hη : 0 < η) :
    η * log (1+y/2) ≤ η * log (1+s/2) + η/(s+2) * (y-s) := by
  have hy₀ : 0 < 1 + y/2 := by positivity
  have hs₀ : 0 < 1 + s/2 := by positivity
  have h := log_le_sub_one_of_pos (div_pos hy₀ hs₀)
  rw [log_div hy₀.ne' hs₀.ne'] at h
  have he : (1+y/2)/(1+s/2) - 1 = (y-s)/(s+2) := by
    field_simp
    ring
  rw [he] at h
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left h hη.le]

/-- The two log losses are exactly the available slack in the first two
tangents. The third tangent is used without its slack. -/
private lemma axisLevel_tangent (hc : AxisChecks a b η r s k V M px py I)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    axisLevel x y a b η +
      (a * (axisJ x y / axisJ r s - 1 - log (axisJ x y / axisJ r s)) +
       b * (axisJ y x / axisJ s r - 1 - log (axisJ y x / axisJ s r))) ≤
    axisLevel r s a b η + (axisTX a b η r s - axisDH b η r) * (x-r) +
      axisTY a b η r s * (y-s) := by
  have hr : 0 ≤ r := by linarith only [hc.hk, hc.hr]
  rw [axisLoss_eq a hx hy hr hc.hs, axisLoss_eq b hy hx hc.hs hr]
  unfold axisLevel axisTX axisTY
  linarith only [axisY_tangent hy hc.hs hc.hη]

private lemma axisPay (hc : AxisChecks a b η r s k V M px py I)
    (hx : k ≤ x) (hy : 0 ≤ y) :
    privateH x b η - privateH r b η - axisDH b η r * (x-r) ≤
      a * (axisJ x y / axisJ r s - 1 - log (axisJ x y / axisJ r s)) +
      b * (axisJ y x / axisJ s r - 1 - log (axisJ y x / axisJ s r)) := by
  have hx₂ := hc.hk.trans_le hx
  have hr₂ := hc.hk.trans_le hc.hr
  have hx₀ : 0 ≤ x := by linarith only [hx₂]
  have hr₀ : 0 ≤ r := by linarith only [hr₂]
  have hdisp : 3 * (x-r) =
      4 * (axisJ y x - axisJ s r) - 2 * (axisJ x y - axisJ r s) := by
    unfold axisJ
    ring
  have hLoss := outputLossCutoff hc.ha hc.hb (axisJ_pos hx₀ hy) (axisJ_pos hy hx₀)
    (axisJ_pos hr₀ hc.hs) (axisJ_pos hc.hs hr₀) hc.hV hc.hM
    hc.hvar hc.hJm hc.hLm hdisp hx hc.hr
  have hPay := mul_le_mul_of_nonneg_left
    (quadraticBound hc.hk hc.hr hx hc.hV hc.hM hc.quad) (sq_nonneg (x-r))
  rw [← mul_div_assoc, mul_one] at hPay
  rw [privateH_sub hx₂ hr₂ hc.hb hc.hη]
  exact (privateRemainder hx₂ hr₂ hc.hb.le hc.hη.le).trans (hPay.trans hLoss)

/-- The relaxed envelope is bounded globally throughout the large-x range. -/
theorem axisEnvelopeTangent (hc : AxisChecks a b η r s k V M px py I)
    (hx : k ≤ x) (hy : 0 ≤ y) :
    axisLevel x y a b η + privateH x b η ≤ I + px*x + py*y := by
  have hx₀ : 0 ≤ x := by linarith only [hc.hk, hx]
  linarith only [axisPay hc hx hy, axisLevel_tangent hc hx₀ hy, hc.intercept,
    mul_le_mul_of_nonneg_right hc.htx hx₀, mul_le_mul_of_nonneg_right hc.hty hy]

private lemma axisLog_nonneg (a : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ a * (axisJ x y / axisJ r s - 1 - log (axisJ x y / axisJ r s)) :=
  mul_nonneg ha.le (sub_nonneg.mpr (log_le_sub_one_of_pos
    (div_pos (axisJ_pos hx hy) (axisJ_pos hr hs))))

theorem axisSmallTangent (hc : AxisChecks a b η r s k V M px py I)
    (hs : AxisSmallChecks a b η r s k I) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    axisLevel x y a b η + (b + η) * log 2 ≤ I + px*x + py*y := by
  have hr : 0 ≤ r := by linarith only [hc.hk, hc.hr]
  have htx : axisTX a b η r s - axisDH b η r ≤ px := (sub_le_self _ hs.slope).trans hc.htx
  linarith only [axisLevel_tangent hc hx hy, hs.intercept,
    axisLog_nonneg a hc.ha hx hy hr hc.hs, axisLog_nonneg b hc.hb hy hx hc.hs hr,
    mul_le_mul_of_nonneg_right htx hx, mul_le_mul_of_nonneg_right hc.hty hy]

/-- For either orientation, the large-x comparison holds for every physical split. -/
theorem axisTangent (hc : AxisChecks a b η r s k V M px py I)
    (hx : k ≤ x) (hw : 0 ≤ w) (hwy : w ≤ y) :
    privateScore y x w 0 a b η ≤ I + px*x + py*y := by
  have hx₀ : 0 ≤ x := by linarith only [hc.hk, hx]
  have hy := hw.trans hwy
  obtain ⟨hh, hh'⟩ := privateB_recip hw
  rw [privateScore_axis_eq hx₀ hy hw]
  exact le_trans (add_le_add le_rfl (privateB_le_H (hc.hk.trans_le hx) hh hh' hc.hb hc.hη))
    (axisEnvelopeTangent hc hx hy)

/-- If the zero-h intercept also passes, the same plane works at all powers.
For the reverse axis, swap the users before applying this theorem. -/
theorem axisTangentAll (hc : AxisChecks a b η r s k V M px py I)
    (hs : AxisSmallChecks a b η r s k I) (hx : 0 ≤ x) (hw : 0 ≤ w) (hwy : w ≤ y) :
    privateScore y x w 0 a b η ≤ I + px*x + py*y := by
  rcases le_total k x with hk | hk
  · exact axisTangent hc hk hw hwy
  have hy := hw.trans hwy
  obtain ⟨hh, hh'⟩ := privateB_recip hw
  have hcap := privateB_zero_cap hx hk hh hh' hc.hb.le hc.hη.le hs.cap
  rw [privateScore_axis_eq hx hy hw]
  exact le_trans (add_le_add le_rfl hcap) (axisSmallTangent hc hs hx hy)

end
end Noiseberg
