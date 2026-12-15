import Noiseberg.DenseMoments
import Noiseberg.DenseEndpoints
import Noiseberg.OutputFloor

/-! Kernel verification of the six E-state entropy enclosures. -/

namespace Noiseberg.Dense

open Noiseberg.States

private abbrev checkRow (r : Rx) (i : ℕ) : Prop :=
  0 < floor r i ∧ floor r i ≤ 1 ∧ outputMoment r i 1 = 0 ∧
  outputLo r i ≤ entropyRatLo (outputMoment r i) ∧
  entropyRatHi (outputMoment r i) (floor r i) ≤ outputHi r i

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem checkOne0 : checkRow .one 0 := by decide +kernel
private theorem checkOne1 : checkRow .one 1 := by decide +kernel
private theorem checkOne2 : checkRow .one 2 := by decide +kernel
private theorem checkTwo0 : checkRow .two 0 := by decide +kernel
private theorem checkTwo1 : checkRow .two 1 := by decide +kernel
private theorem checkTwo2 : checkRow .two 2 := by decide +kernel
end

private theorem checkRows (r : Rx) (i : ℕ) (hi : i ≤ 2) : checkRow r i := by
  have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  cases r <;> rcases hc with rfl | rfl | rfl
  · exact checkOne0
  · exact checkOne1
  · exact checkOne2
  · exact checkTwo0
  · exact checkTwo1
  · exact checkTwo2

theorem outputFloorPos (r : Rx) (i : ℕ) (hi : i ≤ 2) : 0 < (floor r i : ℝ) := by
  exact_mod_cast (checkRows r i hi).1

theorem outputFloorLeOne (r : Rx) (i : ℕ) (hi : i ≤ 2) : (floor r i : ℝ) ≤ 1 := by
  exact_mod_cast (checkRows r i hi).2.1

/-- Twice the relative entropy in nats, with the density perturbation
given by the dense table for the indicated receiver and decoding step. -/
theorem outputEntropyBound (r : Rx) (i : ℕ) (hi : i ≤ 2) :
    gaussianEntropy2 ((poly (coeffs r i) (den r i)).map (Rat.castHom ℝ)) ∈
      Set.Icc (outputLo r i : ℝ) (outputHi r i : ℝ) := by
  obtain ⟨hm, hm1, hz, hl, hu⟩ := checkRows r i hi
  have hb := gaussian_rat_entropy_of_moments (poly (coeffs r i) (den r i)) (outputMoment r i)
    hm hm1 (outputFloor r i hi) (fun k _ _ ↦ (moment_eq _ _ k).symm) hz
  exact ⟨le_trans (by exact_mod_cast hl) hb.1, le_trans hb.2 (by exact_mod_cast hu)⟩

end Noiseberg.Dense

#print axioms Noiseberg.Dense.outputEntropyBound
