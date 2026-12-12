import Mathlib.Analysis.Real.Sqrt

/-! Standalone scalar contracts for the M30 metric-band estimates. -/

namespace Step4PR333Expected.M30MetricBand

def TestMargin : Prop :=
  ∀ (size dimension tested : ℝ), 1000 ≤ size → 0 < dimension →
    2 * dimension / size ^ 2 ≤ tested →
    Real.sqrt (19 * dimension * tested / size ^ 4) +
      (1001 / 1000 : ℝ) * dimension / size ^ 4 ≤ tested / 200

def LargeMass : Prop :=
  ∀ (size capacity dimension tested mass : ℝ),
    1000 ≤ size → 0 < capacity → 0 < dimension → 2 * dimension / size ^ 2 ≤ tested →
    (capacity / dimension) * (tested - Real.sqrt (19 * dimension * tested / size ^ 4) -
      (1001 / 1000 : ℝ) * dimension / size ^ 4) ≤ mass →
    (199 / 200 : ℝ) * ((capacity / dimension) * tested) ≤ mass

def RankTail : Prop :=
  ∀ (size capacity dimension tested mass transported loss condition : ℝ),
    1000 ≤ size → 0 < capacity → 0 < dimension → 2 * dimension / size ^ 2 ≤ tested →
    1 ≤ condition → condition ≤ 199 / 50 →
    (capacity / dimension) * (tested - Real.sqrt (19 * dimension * tested / size ^ 4) -
      (1001 / 1000 : ℝ) * dimension / size ^ 4) ≤ mass →
    loss ≤ (199 / (100 * condition) - 1 / 2) * capacity / size ^ 2 →
    mass / condition - loss ≤ transported → transported < (capacity / dimension) * tested / 4 → False

def AngleTail : Prop :=
  ∀ (size capacity dimension tested mass transported angleCost : ℝ),
    1000 ≤ size → 0 < capacity → 0 < dimension → 2 * dimension / size ^ 2 ≤ tested →
    (capacity / dimension) * (tested - Real.sqrt (19 * dimension * tested / size ^ 4) -
      (1001 / 1000 : ℝ) * dimension / size ^ 4) ≤ mass →
    0 ≤ transported → transported < (capacity / dimension) * tested / 4 → 0 ≤ angleCost →
    angleCost ≤ (4 / 25 : ℝ) * capacity / size ^ 2 →
    Real.sqrt mass ≤ Real.sqrt (2 * transported) + Real.sqrt angleCost → False

end Step4PR333Expected.M30MetricBand
