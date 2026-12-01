import R7Prop_MSM_canary_supplier
namespace OPICAMSM.Canary
def consumer : Prop := (∃ d : ℕ, d = 0) → ∃ d : ℕ, ∀ B : ℕ, d = 0 ∧ B ≤ B
end OPICAMSM.Canary
