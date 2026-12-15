import Noiseberg.DenseKernel
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Interpretation of a dense integer coefficient table with a common denominator. -/

namespace Noiseberg.Dense

open Polynomial

noncomputable section

def raw : List ℤ → Polynomial ℚ
  | [] => 0
  | a :: p => C (a : ℚ) + X * raw p

def poly (c : List ℤ) (d : ℕ) : Polynomial ℚ :=
  C (d : ℚ)⁻¹ * raw c

end
end Noiseberg.Dense
