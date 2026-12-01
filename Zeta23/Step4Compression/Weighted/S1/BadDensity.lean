import Zeta23.Step4Compression.Weighted.S1.CountingDefinitions
import Zeta23.Step4Compression.Weighted.S1.PopulationCounting
import Zeta23Arithmetic.Lib.Analytic.QuadraticTwist.ZeroFreeTwist

noncomputable section
open Finset Filter Real Complex DirichletCharacter Asymptotics
open scoped Topology BigOperators
open Zeta23.OPICATerminal.Weighted Zeta23.Step4Compression.Common

namespace Zeta23.Step4Compression.Weighted.S1

/-- Finite union of the actual character-wise twist density estimates. -/
theorem bad_count_power_saving (b T : ℝ) (hb : 1/2 < b) (_hT : 0 ≤ T) :
    PowerSavingCount (Bad b T) := by
  classical
  let η₀ : ℝ := min 1 ((b-1/2)/9)/2
  have he : 0 < η₀ := by dsimp [η₀]; positivity
  have he1 : η₀ < 1 := by
    dsimp [η₀]; linarith [min_le_left (1:ℝ) ((b-1/2)/9)]
  have heb : 1/2+9*η₀ ≤ b := by
    dsimp [η₀]; linarith [min_le_right (1:ℝ) ((b-1/2)/9)]
  let A (ξ : DirichletCharacter ℂ 18480) (X : ℕ) :=
    (Ioc 0 X).filter (fun d => ∃ _ : Fact d.Prime,
      d%8=7 ∧ (18480:ℕ).Coprime d ∧ ∃ s : ℂ,
        1/2+9*η₀ ≤ s.re ∧ |s.im| ≤ T ∧ entireL (quadTwist ξ d) s = 0)
  have hc : ∀ ξ : DirichletCharacter ℂ 18480, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ X : ℕ in atTop, ((A ξ X).card:ℝ) ≤ C*(X:ℝ)^(1-η₀/2) := by
    intro ξ
    obtain ⟨C,hC,hbound⟩ := (zero_density_quadTwist ξ (η:=η₀) he T).exists_pos
    refine ⟨C,hC,?_⟩
    filter_upwards [hbound.bound] with X hx
    simpa [A, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) (1-η₀/2))] using hx
  choose C hC hbound using hc
  have hall := (Filter.eventually_all).2 hbound
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp hall
  let Ctot : ℝ := 1+∑ ξ, C ξ
  refine ⟨η₀/2, by positivity, by linarith, Ctot, ?_, X₀, ?_⟩
  · have hs : 0 ≤ ∑ ξ, C ξ := Finset.sum_nonneg fun ξ _ => (hC ξ).le
    dsimp [Ctot]; linarith
  · intro X hX
    let B := (range (X+1)).filter (fun n => ∃ p : Nat.Primes, (p:ℕ)=n ∧ p∈Bad b T)
    have hsub : B ⊆ (univ : Finset (DirichletCharacter ℂ 18480)).biUnion (fun ξ => A ξ X) := by
      intro n hn
      rcases mem_filter.mp hn with ⟨hcut,p,hpn,hp⟩
      subst n
      have hp' : AllowedPrime p ∧ ¬ TwistsAvoid p b T := hp
      have hfact := allowed_prime_facts hp'.1
      have hnz := p.property.pos
      have hle : (p:ℕ) ≤ X := by simpa using Nat.lt_succ_iff.mp (mem_range.mp hcut)
      have hbad := hp'.2
      unfold TwistsAvoid at hbad
      push_neg at hbad
      obtain ⟨ξ,s,hs,hi,hzero⟩ := hbad
      refine mem_biUnion.mpr ⟨ξ,mem_univ _,?_⟩
      apply mem_filter.mpr
      refine ⟨mem_Ioc.mpr ⟨hnz,hle⟩,⟨⟨p.property⟩,hfact.1,hfact.2,s,heb.trans hs,hi,hzero⟩⟩
    have hcards : B.card ≤ ∑ ξ, (A ξ X).card :=
      (card_le_card hsub).trans card_biUnion_le
    have hcast : (B.card:ℝ) ≤ ∑ ξ, ((A ξ X).card:ℝ) := by exact_mod_cast hcards
    change (B.card:ℝ) ≤ Ctot*(X:ℝ)^(1-η₀/2)
    calc
      _ ≤ ∑ ξ, ((A ξ X).card:ℝ) := hcast
      _ ≤ ∑ ξ, C ξ*(X:ℝ)^(1-η₀/2) := sum_le_sum fun ξ _ => hX₀ X hX ξ
      _ = (∑ ξ,C ξ)*(X:ℝ)^(1-η₀/2) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [Ctot]; linarith)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem countRich_twist_selection (G : Set Nat.Primes) (b T : ℝ)
    (hallowed : ∀ d ∈ G, AllowedPrime d) (hG : CountRich G)
    (hb : 1/2 < b) (hT : 0 ≤ T) :
    ∃ d ∈ G, TwistsAvoid d b T := by
  obtain ⟨d,hd,hn⟩ := countRich_not_subset_power_saving G (Bad b T) hG
    (bad_count_power_saving b T hb hT)
  refine ⟨d,hd,?_⟩
  by_contra h
  exact hn ⟨hallowed d hd,h⟩

end Zeta23.Step4Compression.Weighted.S1
