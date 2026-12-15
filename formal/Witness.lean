import Noiseberg

/- A consumer of the compiled result can check the witness without using
any project-specific definitions in the proposition. Rates are in bits. -/
open InfoTheory.Problems.GaussianInterferenceChannel

theorem concrete_counterexample :
    let a : ℝ := Real.sqrt (1/2)
    let r : ℝ := (6514584921748381626 / 10^18) / Real.log 2
    let s : ℝ := (66185452415463646 / 10^18) / Real.log 2
    InGaussianICAchievable a a 512000 6400 r s ∧
    ∀ p ∈ closure {p : ℝ × ℝ | InGaussianHKRegion a a 512000 6400 p.1 p.2},
      p.1 + p.2 + (4921 / 10^18) / Real.log 2 ≤ r + s := by
  have h := Noiseberg.operational
  have h₁ : Noiseberg.firstBits = (6514584921748381626 / 10^18) / Real.log 2 := by
    unfold Noiseberg.firstBits Noiseberg.rateC1 Noiseberg.rateP1
    ring
  have h₂ : Noiseberg.secondBits = (66185452415463646 / 10^18) / Real.log 2 := by
    unfold Noiseberg.secondBits Noiseberg.rateC2 Noiseberg.rateP2
    ring
  rw [h₁, h₂] at h
  refine ⟨h, fun p hp => ?_⟩
  have b : p.1 + p.2 ≤ Noiseberg.gaussianCeiling / Real.log 2 :=
    Noiseberg.gaussian_upper Noiseberg.cross_sq Noiseberg.cross_sq hp
  refine (add_le_add b le_rfl).trans_eq ?_
  unfold Noiseberg.gaussianCeiling
  ring

example : ¬ InfoTheory.Problems.GaussianInterferenceChannel.Statement := Noiseberg.disproof
#print axioms concrete_counterexample
#print axioms Noiseberg.disproof
