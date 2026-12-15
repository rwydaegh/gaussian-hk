import Noiseberg.DenseBounds
import Noiseberg.DenseNormalization

namespace Noiseberg.States

/-- Receiver two sends no private signal during E. -/
def rowIndex (s : Phase) (r : Rx) (i : ℕ) : Option ℕ :=
  if s = .E then
    if i ≤ 2 then some i else if r = .two ∧ i = 3 then some 2 else none
  else none

theorem rowIndex_le {s : Phase} {r : Rx} {i j : ℕ} (h : rowIndex s r i = some j) : j ≤ 2 := by
  unfold rowIndex at h
  split_ifs at h <;> simp_all

noncomputable def outputPoly (s : Phase) (r : Rx) (i : ℕ) : Polynomial ℝ :=
  match rowIndex s r i with
  | none => 0
  | some j => (Dense.poly (Dense.coeffs r j) (Dense.den r j)).map (Rat.castHom ℝ)

theorem outputPoly_E (r : Rx) (i : ℕ) (hi : i ≤ 2) :
    outputPoly .E r i = (Dense.poly (Dense.coeffs r i) (Dense.den r i)).map (Rat.castHom ℝ) := by
  simp [outputPoly, rowIndex, hi]

end Noiseberg.States
