module

public import Zeta23.Step4Compression.Analytic.Perron.FiniteStripGrowth
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! A single pair of horizontal ordinates avoiding all counted occurrences. -/
public section
noncomputable section
open Real Complex Finset Set Filter
namespace Zeta23.Step4Compression.Analytic.Perron

theorem log_le_two_sqrt {x : ℝ} (hx : 0≤x) : Real.log x ≤ 2*Real.sqrt x := by
  have h := Real.log_le_rpow_div hx (by norm_num : (0:ℝ)<1/2)
  rw [← Real.sqrt_eq_rpow] at h
  linarith

/-- Only three bands are needed for uniform separation from every absolute
ordinate. Outside those bands the point is at least one unit away. -/
theorem simultaneous_heights_of_count {ι : Type*} (ρ : ι → ℂ)
    [∀ n : ℕ, Fintype {j : ι // ⌊|(ρ j).im|⌋₊=n}]
    {K : ℝ} (hK : 0≤K) (count : ∀ n : ℕ,
      (Fintype.card {j : ι // ⌊|(ρ j).im|⌋₊=n} : ℝ) ≤ K*Real.log ((n:ℝ)+2))
    (far : ∀ (S : Finset ℝ) (a : ℝ), ∃ T : ℝ, a≤T ∧ T≤a+1 ∧ ∀ y∈S,
      1/(2*((S.card:ℝ)+1)) ≤ |T-y|) :
    ∃ B : ℝ, 1≤B ∧ ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧ ∀ n : ℕ,
      (n:ℝ)+8≤T n ∧ T n≤(n:ℝ)+9 ∧ ∀ j, 1/(B*Real.sqrt (T n)) ≤ |T n-abs (ρ j).im| := by
  classical
  let S (n : ℕ) := Finset.univ.biUnion (fun k : Fin 3 =>
    Finset.univ.image fun j : {i : ι // ⌊|(ρ i).im|⌋₊=n+7+k} => |(ρ j).im|)
  choose T hlow hhi hfar using fun n : ℕ => far (S n) ((n:ℝ)+8)
  refine ⟨24*K+2,by linarith,T,?_,fun n => ⟨hlow n,by linarith [hhi n],?_⟩⟩
  · apply tendsto_atTop_mono' _ (Eventually.of_forall fun n : ℕ => (show (n:ℝ)≤T n by linarith [hlow n]))
    exact tendsto_natCast_atTop_atTop
  have hT : 8≤T n := by linarith [hlow n,Nat.cast_nonneg (α:=ℝ) n]
  have hs : 1≤Real.sqrt (T n) := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hc : ((S n).card : ℝ) ≤ 12*K*Real.sqrt (T n) := by
    have hc' : (S n).card ≤ ∑ k : Fin 3, Fintype.card {i : ι // ⌊|(ρ i).im|⌋₊=n+7+k} := by
      exact (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ =>
        Finset.card_image_le.trans_eq Finset.card_univ))
    have hreal : ((S n).card:ℝ) ≤ ∑ k : Fin 3, (Fintype.card {i : ι // ⌊|(ρ i).im|⌋₊=n+7+k}:ℝ) := by exact_mod_cast hc'
    apply hreal.trans
    calc
      _ ≤ ∑ _ : Fin 3, 4*K*Real.sqrt (T n) := by
        apply Finset.sum_le_sum
        intro k _
        have hk : (k.val:ℝ)≤2 := by exact_mod_cast (show k.val≤2 by omega)
        have hsq : Real.sqrt (((n+7+k.val:ℕ):ℝ)+2) ≤ 2*Real.sqrt (T n) := by
          have h1 := Real.sq_sqrt (show (0:ℝ)≤((n+7+k.val:ℕ):ℝ)+2 by positivity)
          have h2 := Real.sq_sqrt (show 0≤T n by linarith)
          push_cast at h1 ⊢
          nlinarith [Real.sqrt_nonneg (T n),hlow n]
        have h := (count (n+7+k)).trans (mul_le_mul_of_nonneg_left (log_le_two_sqrt (by positivity)) hK)
        nlinarith only [h,mul_le_mul_of_nonneg_left hsq hK]
      _ = _ := by simp; ring
  intro j
  have d1 : 0<2*(((S n).card : ℝ)+1) := by positivity
  have dd : 2*(((S n).card : ℝ)+1) ≤ (24*K+2)*Real.sqrt (T n) := by linarith
  have dsmall := one_div_le_one_div_of_le d1 dd
  by_cases hj : |(ρ j).im| ∈ S n
  · exact dsmall.trans (hfar n _ hj)
  · have hδ : 1/((24*K+2)*Real.sqrt (T n)) ≤ 1 := dsmall.trans ((div_le_iff₀ d1).mpr (by have h := Nat.cast_nonneg (α:=ℝ) (S n).card; linarith))
    apply hδ.trans
    by_contra! h
    obtain ⟨h1,h2⟩ := abs_lt.mp h
    have hfl := Nat.floor_le (abs_nonneg (ρ j).im)
    have hfl' := Nat.lt_floor_add_one |(ρ j).im|
    let m := ⌊|(ρ j).im|⌋₊
    have hm1 : n+7≤m := by
      by_contra! bad
      have hh : (m:ℝ)+1≤(n:ℝ)+7 := by exact_mod_cast (show m+1≤n+7 by omega)
      dsimp [m] at hh
      linarith [hlow n]
    have hm2 : m≤n+9 := by
      by_contra! bad
      have hh : (n:ℝ)+10≤(m:ℝ) := by exact_mod_cast (show n+10≤m by omega)
      dsimp [m] at hh
      linarith [hhi n]
    let k : Fin 3 := ⟨m-(n+7),by omega⟩
    have he : m=n+7+k := by dsimp [k]; omega
    exact hj (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨⟨j,he⟩,Finset.mem_univ _,rfl⟩⟩)

end Zeta23.Step4Compression.Analytic.Perron
