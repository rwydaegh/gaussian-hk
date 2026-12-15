import Noiseberg.Quadratic
import Noiseberg.Rates

/-! Exact data for the affine comparison in `direct/short_logs.py`.
The E and R contacts are shifted by 10⁻²⁷ in both coordinates.
`Quadratic` defines the first coordinates and the common weights. -/

namespace Noiseberg

noncomputable section

def quadP0 : ℝ := 512106821918774044253586059709483209294 / 10^33
def quadQ0 : ℝ := 631316357145296051828961458051146252972 / 10^35
def quadSE : ℝ := 510028462120150740543597880022773672652 / 10^33 + 1 / 10^27
def quadSR : ℝ := 122811389575199716006791810054432273421 / 10^34 + 1 / 10^27

def quadA0 : ℝ := 1 + quadP0 + quadQ0 / 2
def quadN0 : ℝ := 1 + quadQ0 + quadP0 / 2
def quadV0 : ℝ := 2 * (1 + quadP0) / (2 + quadP0)
def quadNT : ℝ := 101 * quadN0 / 100

/-- Prices from the tangent at the base contact. -/
def quadPP : ℝ :=
  (1 + quadEta) / quadA0 + quadBeta / (2 * quadN0) +
    quadBeta * (1 / ((quadP0 + 1) * (quadP0 + 2)))

def quadPQ : ℝ := (1 + quadEta) / (2 * quadA0) + quadBeta / quadN0

/-- Maximum permitted intercept, with the budget charges subtracted. -/
def quadGoal : ℝ :=
  2 * (1 + quadBeta + quadEta) * gaussianCeiling - quadPP * 512000 - quadPQ * 6400

/- E has (a,b) = (1,β) and (x,y) = (q,p). -/
def quadEJ : ℝ := 1 + quadSE + quadRE / 2
def quadEL : ℝ := 1 + quadRE + quadSE / 2
def quadEY : ℝ := 1 + quadSE / 2
def quadEB : ℝ := 2 * quadBeta * quadRE / ((quadBeta + quadEta) * (quadRE - 2))
def quadED : ℝ := quadEta * quadRE / (quadBeta + quadEta)
def quadEDh : ℝ := quadEta / quadRE - 2 * quadBeta / (quadRE * (quadRE - 2))
def quadETx : ℝ := 1 / (2 * quadEJ) + quadBeta / quadEL + quadEDh
def quadETy : ℝ := 1 / quadEJ + quadBeta / (2 * quadEL) + quadEta / (quadSE + 2)

/- R has (a,b) = (β,1) and (x,y) = (p,q). -/
def quadRJ : ℝ := 1 + quadSR + quadRR / 2
def quadRL : ℝ := 1 + quadRR + quadSR / 2
def quadRY : ℝ := 1 + quadSR / 2
def quadRB : ℝ := 2 * 1 * quadRR / ((1 + quadEta) * (quadRR - 2))
def quadRD : ℝ := quadEta * quadRR / (1 + quadEta)
def quadRDh : ℝ := quadEta / quadRR - 2 * 1 / (quadRR * (quadRR - 2))
def quadRTx : ℝ := quadBeta / (2 * quadRJ) + 1 / quadRL + quadRDh
def quadRTy : ℝ := quadBeta / quadRJ + 1 / (2 * quadRL) + quadEta / (quadSR + 2)

end
end Noiseberg
