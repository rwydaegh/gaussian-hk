import Noiseberg.Assembly
import Noiseberg.Base
import Noiseberg.Contacts

/-! Unconditional upper certificate for all powers, averaged row by row. -/
namespace Noiseberg

theorem global_certificate (p q u v : ℝ)
    (hu : 0 ≤ u) (hup : u ≤ p) (hv : 0 ≤ v) (hvq : v ≤ q) :
    privateScore p q u v 1 quadBeta quadEta ≤ quadGoal + quadPP * p + quadPQ * q := by
  apply quad_reduce hu hup hv hvq
  · rcases le_total q 6482 with h | h
    · exact (smallE hu hup (hv.trans hvq) h).trans (base_le p q)
    · rw [add_right_comm quadGoal]
      exact axisTangent checksE h hu hup
  · rw [privateScore_swap]
    exact axisTangentAll checksR smallR (hu.trans hup) hv hvq

theorem gaussian_plane {a b : ℝ} (ha : a ^ 2 = 1 / 2) (hb : b ^ 2 = 1 / 2) :
    HasPlane a b 512000 6400 (gaussianCeiling / Real.log 2) :=
  plane_from_global ha hb quadPP_pos.le quadPQ_pos.le global_certificate

open InfoTheory.Problems.GaussianInterferenceChannel

/-- This upper bound is in bits per channel use, with the exact natural-log
ceiling divided by log 2. It includes the closure and unbounded phase powers. -/
theorem gaussian_upper {a b : ℝ} (ha : a ^ 2 = 1 / 2) (hb : b ^ 2 = 1 / 2) :
    closure {p : ℝ × ℝ | InGaussianHKRegion a b 512000 6400 p.1 p.2} ⊆
      {p : ℝ × ℝ | p.1 + p.2 ≤ gaussianCeiling / Real.log 2} :=
  closed_bound (gaussian_plane ha hb)

end Noiseberg

#print axioms Noiseberg.gaussian_upper
