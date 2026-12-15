import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The private logarithm remainder is paid for by the joint tangent loss
on the entire half-line starting at k. -/
namespace Noiseberg

noncomputable section

/-- Coefficients in ascending powers of x-k after clearing the denominators. -/
def QuadraticCoeffs (b η r k V M : ℝ) : Prop :=
  let A := 4*b / (r*(r-2))
  let B := 3*η / r
  let S := V + M*(r-k)
  let d₀ := A*(r+2*k) - B*(k-2)
  let d₁ := 2*A - B
  0 ≤ (k-2)*(r+2*k) - d₀*S ∧
  0 ≤ (r+2*k) + 2*(k-2) - d₁*S - d₀*M ∧
  0 ≤ 2 - d₁*M

private lemma shiftedPolynomial (A B r k V M x : ℝ) :
    (x-2)*(r+2*x) - (A*(r+2*x) - B*(x-2))*(V+M*(x+r-2*k)) =
    let S := V + M*(r-k)
    let d₀ := A*(r+2*k) - B*(k-2)
    let d₁ := 2*A - B
    ((k-2)*(r+2*k) - d₀*S) +
    ((r+2*k) + 2*(k-2) - d₁*S - d₀*M)*(x-k) +
    (2 - d₁*M)*(x-k)^2 := by
  dsimp
  ring

theorem quadraticBound {x r b η k V M : ℝ} (hk : 2 < k) (hr : k ≤ r)
    (hx : k ≤ x) (hV : 0 < V) (hM : 0 ≤ M) (hc : QuadraticCoeffs b η r k V M) :
    2*b / (r*(r-2)*(x-2)) - 3*η / (2*r*(r+2*x)) ≤ 1 / (2*(V+M*(x+r-2*k))) := by
  have hx₂ := sub_pos.mpr (hk.trans_le hx)
  have hr₂ := sub_pos.mpr (hk.trans_le hr)
  have hr₀ : 0 < r := by linarith
  have hx₀ : 0 < x := by linarith
  have hsum : 0 ≤ x+r-2*k := by linarith
  have hden : 0 < 2*(V+M*(x+r-2*k)) := by positivity
  rw [le_div_iff₀ hden, ← sub_nonneg]
  apply nonneg_of_mul_nonneg_left _ (show 0 < (x-2)*(r+2*x) by positivity)
  have clear :
      (1 - (2*b / (r*(r-2)*(x-2)) - 3*η / (2*r*(r+2*x))) *
        (2*(V+M*(x+r-2*k)))) * ((x-2)*(r+2*x)) =
      (x-2)*(r+2*x) - (4*b/(r*(r-2))*(r+2*x) - 3*η/r*(x-2))*(V+M*(x+r-2*k)) := by
    field_simp
    ring
  rw [clear, shiftedPolynomial]
  obtain ⟨h₀,h₁,h₂⟩ := hc
  exact add_nonneg (add_nonneg h₀ (mul_nonneg h₁ (sub_nonneg.mpr hx)))
    (mul_nonneg h₂ (sq_nonneg _))

/- Exact contacts from sprint71/small71/data.txt, with the direct proof's
10⁻²⁷ displacement on each first coordinate. -/
def quadBeta : ℝ := 999735622430187654689872927529346009469 / 10^39
def quadEta : ℝ := 308515762316665101528065758264198828712 / 10^42
def quadRE : ℝ := 799708985384229776785787965434941543943 / 10^35 + 1 / 10^27
def quadRR : ℝ := 50476756167764332259437286123829426455 / 10^32 + 1 / 10^27

theorem quadraticE {x : ℝ} (hx : 6482 ≤ x) :
    2*quadBeta / (quadRE*(quadRE-2)*(x-2)) - 3*quadEta / (2*quadRE*(quadRE+2*x)) ≤
      1 / (2*(241000000000+360000*(x+quadRE-2*6482))) := by
  apply quadraticBound (by norm_num) (by norm_num [quadRE]) hx (by norm_num) (by norm_num)
  norm_num [QuadraticCoeffs, quadBeta, quadEta, quadRE]

theorem quadraticR {x : ℝ} (hx : 6482 ≤ x) :
    2*1 / (quadRR*(quadRR-2)*(x-2)) - 3*quadEta / (2*quadRR*(quadRR+2*x)) ≤
      1 / (2*(500000000000+700000*(x+quadRR-2*6482))) := by
  apply quadraticBound (by norm_num) (by norm_num [quadRR]) hx (by norm_num) (by norm_num)
  norm_num [QuadraticCoeffs, quadEta, quadRR]

end
end Noiseberg
