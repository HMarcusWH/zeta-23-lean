import Zeta23.Step4Compression.Weighted.S1.ConditionalClosure
import Zeta23.Step4Compression.Weighted.S1.IndependentSupplier
import Zeta23.Step4Compression.Weighted.S1.SelectedPrimeConfinement

/-! The S1 terminal declaration names are frozen. Each composition retains the
hybrid arithmetic and analytic inputs of the population supplier. -/
namespace Zeta23.Step4Compression.Weighted.S1

theorem riemannHypothesis_s1_countRich_independent : RiemannHypothesis :=
  rh_of_countRich_supplier countRich_good_supplier

theorem riemannHypothesis_s1_countRich_independent_null_sequence : RiemannHypothesis := by
  obtain ⟨κ, hpos, hlim, hgood⟩ := countRich_good_supplier_null_sequence
  exact rh_of_countRich_cofinal_exponents κ hpos hlim hgood

theorem riemannHypothesis_s1_selected_prime_cofinal : RiemannHypothesis :=
  rh_of_selected_prime_cofinal_supplier selected_prime_cofinal_supplier

end Zeta23.Step4Compression.Weighted.S1
