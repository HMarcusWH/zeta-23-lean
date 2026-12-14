import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! M51: generic Gamma moment and finite-window core, candidate source.
No IsPolar, arithmetic, earlier Gamma-window theorem or terminal import.
This adapts the elementary normalization and signed-tail argument in the
pinned GWIN files; source-level validation only, not a Lean receipt. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Zeta23.Step4Compression.Analytic.GWIN

def m51Weight (k : ℕ) (r v : ℝ) : ℝ := v ^ k * exp (-r * v)
def m51Mass (k : ℕ) (r : ℝ) : ℝ := (k.factorial : ℝ) / r ^ (k + 1)

def M51FixedMoments (E : ℝ → ℝ) (R B : ℝ) : Prop :=
  (∀ v ≥ 0, |E v| ≤ B * exp v) ∧
  ∀ k : ℕ, let F v := v ^ k * exp (-3 * v) * E v
    IntegrableOn F (Ioi 0) ∧ |∫ v in Ioi 0, F v| ≤ (k.factorial : ℝ) * B / R ^ k

theorem m51_mass_pos (k : ℕ) (r : ℝ) (hr : 0 < r) :
    0 < m51Mass k r := by
  unfold m51Mass
  positivity

theorem m51_gamma_integral (k : ℕ) (r : ℝ) (hr : 0 < r) :
    (∫ v : ℝ in Ioi 0, m51Weight k r v) = m51Mass k r := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (k : ℝ) + 1) (r := r) (by positivity) hr
  simp only [show (k : ℝ) + 1 - 1 = (k : ℝ) by ring, Real.rpow_natCast] at h
  rw [Real.Gamma_nat_eq_factorial, ← Nat.cast_succ, Real.rpow_natCast,
    div_pow, one_pow] at h
  calc
    _ = ∫ v : ℝ in Ioi 0, v ^ k * exp (-(r * v)) := by
      simp only [m51Weight, neg_mul]
    _ = _ := h
    _ = _ := by
      unfold m51Mass
      simp only [Nat.succ_eq_add_one]
      ring

theorem m51_gamma_integrable (k : ℕ) (r : ℝ) (hr : 0 < r) :
    IntegrableOn (m51Weight k r) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [m51_gamma_integral k r hr]
  exact (m51_mass_pos k r hr).ne'

theorem m51_mass_ratio (k : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    m51Mass k a = m51Mass k b * (b / a) ^ (k + 1) := by
  unfold m51Mass
  rw [div_pow]
  field_simp [ha.ne', hb.ne'] <;> ring

/-- The order k is arbitrary, and the moment constant B is fixed. -/
theorem m51_signed_integral (E E' : ℝ → ℝ) (R B X : ℝ) (k : ℕ)
    (hR : 0 < R) (hX : 0 ≤ X)
    (hE : M51FixedMoments E R B) (hE' : M51FixedMoments E' R B) :
    let F v := m51Weight k 3 v * (E v - X * E' v)
    IntegrableOn F (Ioi 0) ∧
      |∫ v in Ioi 0, F v| ≤ m51Mass k 3 * (3 * B * (1 + X) * (3 / R) ^ k) := by
  obtain ⟨iE, bE⟩ := hE.2 k
  obtain ⟨iE', bE'⟩ := hE'.2 k
  let W := m51Weight k 3
  change IntegrableOn (fun v => W v * E v) (Ioi 0) at iE
  change IntegrableOn (fun v => W v * E' v) (Ioi 0) at iE'
  change |∫ v in Ioi 0, W v * E v| ≤ (k.factorial : ℝ) * B / R ^ k at bE
  change |∫ v in Ioi 0, W v * E' v| ≤ (k.factorial : ℝ) * B / R ^ k at bE'
  dsimp only
  change IntegrableOn (fun v => W v * (E v - X * E' v)) (Ioi 0) ∧ _
  have he : (fun v => W v * (E v - X * E' v)) =
      (fun v => W v * E v - X * (W v * E' v)) := by
    funext v; ring
  refine ⟨?_, ?_⟩
  · rw [he]
    exact iE.sub (iE'.const_mul X)
  · change |∫ v in Ioi 0, W v * (E v - X * E' v)| ≤ _
    rw [he, integral_sub iE (iE'.const_mul X), integral_const_mul]
    calc
      _ ≤ |∫ v in Ioi 0, W v * E v| + |X * (∫ v in Ioi 0, W v * E' v)| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (∫ v in Ioi 0, W v * E v) (-(X * (∫ v in Ioi 0, W v * E' v)))
      _ ≤ (k.factorial : ℝ) * B / R ^ k + X * ((k.factorial : ℝ) * B / R ^ k) := by
        rw [abs_mul, abs_of_nonneg hX]
        exact add_le_add bE (mul_le_mul_of_nonneg_left bE' hX)
      _ = _ := by
        unfold m51Mass
        rw [div_pow, pow_succ]
        field_simp [hR.ne'] <;> ring

/-- Pointwise negative-tail domination, with no division by a local
moment, no continuity premise, and no unsigned-energy replacement. -/
theorem m51_window_from_paid_gamma (H : ℝ → ℝ) (k : ℕ) (T U q G : ℝ)
    (hq : 0 < q) (hG : 0 ≤ G)
    (hg : ∀ v ≥ 0, q - H v ≤ G * exp v)
    (hI : IntegrableOn (fun v => m51Weight k 3 v * H v) (Ioi 0))
    (hm : |∫ v in Ioi 0, m51Weight k 3 v * H v| ≤ m51Mass k 3 * (q / 4))
    (hl : G * exp (4 * T) * (1 / 2 : ℝ) ^ (k + 1) ≤ q / 8)
    (hu : G * exp (-U) * (3 : ℝ) ^ (k + 1) ≤ q / 8) :
    ∃ v ∈ Icc T U, H v ≤ q := by
  let Z := m51Mass k 3
  have hZ : 0 < Z := m51_mass_pos k 3 (by norm_num)
  let W := m51Weight k 3
  let LL : ℝ → ℝ := fun v => (G * exp (4 * T)) * m51Weight k 6 v
  let UU : ℝ → ℝ := fun v => (G * exp (-U)) * m51Weight k 1 v
  have hW : IntegrableOn W (Ioi 0) := m51_gamma_integrable k 3 (by norm_num)
  have hWi : (∫ v in Ioi 0, W v) = Z := m51_gamma_integral k 3 (by norm_num)
  have hLL : IntegrableOn LL (Ioi 0) :=
    (m51_gamma_integrable k 6 (by norm_num)).const_mul _
  have hUU : IntegrableOn UU (Ioi 0) :=
    (m51_gamma_integrable k 1 (by norm_num)).const_mul _
  have hL : (∫ v in Ioi 0, LL v) ≤ Z * (q / 8) := by
    dsimp only [LL]
    rw [integral_const_mul, m51_gamma_integral k 6 (by norm_num),
      m51_mass_ratio k 6 3 (by norm_num) (by norm_num)]
    rw [show (3 : ℝ) / 6 = 1 / 2 by norm_num]
    calc
      _ = Z * (G * exp (4 * T) * (1 / 2 : ℝ) ^ (k + 1)) := by dsimp [Z]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hZ.le
  have hU : (∫ v in Ioi 0, UU v) ≤ Z * (q / 8) := by
    dsimp only [UU]
    rw [integral_const_mul, m51_gamma_integral k 1 (by norm_num),
      m51_mass_ratio k 1 3 (by norm_num) (by norm_num), div_one]
    calc
      _ = Z * (G * exp (-U) * (3 : ℝ) ^ (k + 1)) := by dsimp [Z]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu hZ.le
  by_contra hn
  have hno : ∀ v ∈ Icc T U, q ≤ H v := by
    intro v hv
    exact le_of_not_ge (fun hh => hn ⟨v, hv, hh⟩)
  have hpoint : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ LL v + UU v + (W v * H v - q * W v) := by
    intro v hv
    have hv0 : 0 ≤ v := le_of_lt hv
    have hW0 : 0 ≤ W v := by dsimp [W, m51Weight]; positivity
    have hL0 : 0 ≤ LL v := by dsimp [LL, m51Weight]; positivity
    have hU0 : 0 ≤ UU v := by dsimp [UU, m51Weight]; positivity
    by_cases hlt : v < T
    · have hcharge := mul_le_mul_of_nonneg_left (hg v hv0) hW0
      have he : exp (-3 * v) * exp v ≤ exp (4 * T) * exp (-6 * v) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have hdom : W v * (G * exp v) ≤ LL v := calc
        _ = (G * v ^ k) * (exp (-3 * v) * exp v) := by dsimp [W, m51Weight]; ring
        _ ≤ (G * v ^ k) * (exp (4 * T) * exp (-6 * v)) :=
          mul_le_mul_of_nonneg_left he (by positivity)
        _ = _ := by dsimp [LL, m51Weight]; ring
      nlinarith only [hcharge, hdom, hU0]
    · by_cases hgt : U < v
      · have hcharge := mul_le_mul_of_nonneg_left (hg v hv0) hW0
        have he : exp (-3 * v) * exp v ≤ exp (-U) * exp (-v) := by
          rw [← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        have hdom : W v * (G * exp v) ≤ UU v := calc
          _ = (G * v ^ k) * (exp (-3 * v) * exp v) := by dsimp [W, m51Weight]; ring
          _ ≤ (G * v ^ k) * (exp (-U) * exp (-v)) :=
            mul_le_mul_of_nonneg_left he (by positivity)
          _ = _ := by dsimp [UU, m51Weight]; ring
        nlinarith only [hcharge, hdom, hL0]
      · have hcharge := mul_le_mul_of_nonneg_right
          (hno v ⟨le_of_not_gt hlt, le_of_not_gt hgt⟩) hW0
        linarith only [hcharge, hL0, hU0]
  have hpos := setIntegral_nonneg (μ := volume) measurableSet_Ioi hpoint
  change IntegrableOn (fun v => W v * H v) (Ioi 0) at hI
  have hsum := integral_add (hLL.add hUU) (hI.sub (hW.const_mul q))
  have hleft := integral_add hLL hUU
  have hright := integral_sub hI (hW.const_mul q)
  simp only [Pi.add_apply, Pi.sub_apply] at hsum hleft hright
  have hscalar : (∫ v in Ioi 0, q * W v) = q * Z := by
    rw [integral_const_mul, hWi]
  rw [hsum, hleft, hright, hscalar] at hpos
  change |∫ v in Ioi 0, W v * H v| ≤ Z * (q / 4) at hm
  have hqZ : 0 < Z * q := mul_pos hZ hq
  linarith only [hpos, hL, hU, (abs_le.mp hm).2, hqZ]

end Zeta23.Step4Compression.Analytic.GWIN
