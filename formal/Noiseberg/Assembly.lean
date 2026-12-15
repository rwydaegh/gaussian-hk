import Noiseberg.Envelope
import Noiseberg.Units
import Noiseberg.Unbounded
import Noiseberg.Numbers

namespace Noiseberg

theorem smallE {p q u : ℝ} (hu : 0 ≤ u) (hup : u ≤ p) (hq : 0 ≤ q)
    (hk : q ≤ 6482) :
    privateScore p q u 0 1 quadBeta quadEta ≤ privatePlane p q quadBeta quadEta quadP0 quadQ0 := by
  have hb : 0 ≤ quadBeta := by norm_num [quadBeta]
  have he : 0 ≤ quadEta := by norm_num [quadEta]
  have hp := hu.trans hup
  refine le_trans ?_ (privateScore_base_cap hp hq hb he (by norm_num [quadP0]) (by norm_num [quadQ0]))
  rw [privateScore_axis_eq hq hp hu, privateScore_axis_eq hq hp hp]
  exact add_le_add_right (privateB_cap_power hq hk hu hup hb he (by norm_num [quadBeta, quadEta])) _

/-- Conversion of the affine upper bound at the two budgets. -/
theorem plane_from_global {a b : ℝ} (ha : a ^ 2 = 1 / 2) (hb : b ^ 2 = 1 / 2)
    (hl : 0 ≤ quadPP) (hk : 0 ≤ quadPQ)
    (globalBound : ∀ p q u v : ℝ, 0 ≤ u → u ≤ p → 0 ≤ v → v ≤ q →
      privateScore p q u v 1 quadBeta quadEta ≤ quadGoal + quadPP*p + quadPQ*q) :
    HasPlane a b 512000 6400 (gaussianCeiling / Real.log 2) := by
  apply hasPlane_of_privateScore (B := 2 * (1 + quadBeta + quadEta) * gaussianCeiling)
    ha hb (show 0 ≤ quadBeta by norm_num [quadBeta]) (show 0 ≤ quadEta by norm_num [quadEta]) hl hk
  · intro p q u v hu hp hv hq
    refine (globalBound p q u v hu hp hv hq).trans (le_of_eq ?_)
    unfold quadGoal
    ring
  · have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
    apply le_of_eq
    field_simp

end Noiseberg
