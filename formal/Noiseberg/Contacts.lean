import Noiseberg.AxisTangent
import Noiseberg.LogRows

/-! Exact axis checks for the two displaced contacts. The upper bounds for
the logarithms enter only through the three intercept comparisons. -/
namespace Noiseberg

private lemma beta_nn : 0 ≤ quadBeta := by norm_num [quadBeta]
private lemma eta_nn : 0 ≤ quadEta := by norm_num [quadEta]

local macro "contact_num" : tactic =>
  `(tactic| norm_num [axisTX, axisTY, axisJ, axisDH, QuadraticCoeffs,
    quadGoal, gaussianCeiling, quadPP, quadPQ, quadA0, quadN0, quadP0, quadQ0,
    quadRE, quadSE, quadRR, quadSR, quadBeta, quadEta])

theorem checksE :
    AxisChecks 1 quadBeta quadEta quadRE quadSE 6482 241000000000 360000 quadPQ quadPP quadGoal := by
  constructor
  case intercept =>
    have level := add_le_add (add_le_add (mul_le_mul_of_nonneg_left logEJ_le zero_le_one)
      (mul_le_mul_of_nonneg_left logEL_le beta_nn)) (mul_le_mul_of_nonneg_left logEY_le eta_nn)
    have priv := add_le_add (mul_le_mul_of_nonneg_left logEB_le beta_nn)
      (mul_le_mul_of_nonneg_left logED_le eta_nn)
    refine (sub_le_sub (sub_le_sub (add_le_add level priv) le_rfl) le_rfl).trans ?_
    contact_num
  all_goals contact_num

theorem checksR :
    AxisChecks quadBeta 1 quadEta quadRR quadSR 6482 500000000000 700000 quadPP quadPQ quadGoal := by
  constructor
  case intercept =>
    have level := add_le_add (add_le_add (mul_le_mul_of_nonneg_left logRJ_le beta_nn)
      (mul_le_mul_of_nonneg_left logRL_le zero_le_one)) (mul_le_mul_of_nonneg_left logRY_le eta_nn)
    have priv := add_le_add (mul_le_mul_of_nonneg_left logRB_le zero_le_one)
      (mul_le_mul_of_nonneg_left logRD_le eta_nn)
    refine (sub_le_sub (sub_le_sub (add_le_add level priv) le_rfl) le_rfl).trans ?_
    contact_num
  all_goals contact_num

theorem smallR : AxisSmallChecks quadBeta 1 quadEta quadRR quadSR 6482 quadGoal := by
  constructor
  case intercept =>
    have level := add_le_add (add_le_add (mul_le_mul_of_nonneg_left logRJ_le beta_nn)
      (mul_le_mul_of_nonneg_left logRL_le zero_le_one)) (mul_le_mul_of_nonneg_left logRY_le eta_nn)
    have priv := mul_le_mul_of_nonneg_left logUpperTwo (add_nonneg zero_le_one eta_nn)
    refine (sub_le_sub (sub_le_sub (add_le_add level priv) le_rfl) le_rfl).trans ?_
    contact_num
  all_goals contact_num

end Noiseberg
