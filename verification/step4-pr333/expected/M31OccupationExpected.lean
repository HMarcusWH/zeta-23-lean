import Mathlib.Data.Real.Basic

/-! Standalone M31 occupation and two-band angle contracts. -/

namespace Step4PR333Expected.M31Occupation

def RankPrice : Prop :=
  ∀ (cap observed expected : ℝ) (rank : ℕ),
    0 ≤ cap → cap ≤ 1 → expected ≤ cap → (rank : ℝ) ≤ observed →
    (1 - cap) * (rank : ℝ) ≤ max (observed - expected) 0

def SquareCap : Prop :=
  ∀ (cap observed expected secondMoment : ℝ),
    0 ≤ cap → cap ≤ 1 → 0 ≤ observed → expected ≤ cap →
    secondMoment ≤ observed → secondMoment ≤ observed ^ 2 →
    secondMoment ≤ cap * observed + max (observed - expected) 0

def RankObstruction : Prop :=
  ∀ (size capacity occupied error loss : ℝ), 1000 ≤ size → 0 < capacity →
    (99 / 100 : ℝ) * capacity ≤ occupied → error ≤ capacity / 100 →
    occupied - 2 * error ≤ loss → (99 / 200 : ℝ) * capacity / size ^ 2 < loss

def CostObstruction : Prop :=
  ∀ (size capacity occupied error mixing cost : ℝ), 1000 ≤ size → 0 < capacity →
    (99 / 100 : ℝ) * capacity ≤ occupied → error ≤ capacity / 100 →
    (occupied / 2 - error) / 2 ≤ mixing → (5 / 4 : ℝ) * mixing ≤ cost →
    (4 / 25 : ℝ) * capacity / size ^ 2 < cost

def AngleIdentity : Prop :=
  ∀ (scale occupancy : ℝ), 0 < scale → 0 ≤ occupancy → occupancy ≤ 1 →
    1 - (1 + (scale - 1) * occupancy) ^ 2 / (1 + (scale ^ 2 - 1) * occupancy) =
      (scale - 1) ^ 2 * occupancy * (1 - occupancy) / (1 + (scale ^ 2 - 1) * occupancy)

def NecessaryLowTail : Prop :=
  ∀ (threshold rank bad lifted : ℝ), 0 < threshold →
    threshold / 4 * (rank - bad) ≤ lifted → rank - 4 * lifted / threshold ≤ bad

end Step4PR333Expected.M31Occupation
