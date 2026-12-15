import Noiseberg.LogDensity
import Noiseberg.OutputPoly

namespace Noiseberg.States

/-- Law in physical units, before the next layer is removed. -/
noncomputable def scaledOutputLaw (s : Phase) (r : Rx) (k : ℕ) : MeasureTheory.Measure ℝ :=
  scaledPolyLaw (outputPoly s r k) (Real.sqrt (outputVar s r k : ℝ))

end Noiseberg.States
