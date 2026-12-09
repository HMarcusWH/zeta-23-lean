import S34SlackDefinitionExpected

/-!
Independent consumers of the literal expected statements.
Compile after copying the companion expected file to an authenticated stage
and building its actual imports. SOURCE AUTHORED; NOT COMPILED in this handback.
No existing frozen fixture or target is replaced.
-/

namespace S34SlackDefinitionCheck

open Zeta23Arithmetic.Research.Step4Compression.S34Slack
open Step4PR333Expected.S34SlackLiteral

theorem balanced_residual_exact (d : Nat.Primes) (M : ℕ) [NeZero M]
    (s C x : ℝ) :
    balanced_residual d M s C x = BalancedResidual d M s C x := rfl

theorem balanced_good_exact (s : ℝ) (d : Nat.Primes) :
    balancedGood s d = BalancedGood s d := rfl

theorem balanced_supplier_exact :
    independent_slack_or_balanced_supplier_balanced_windows_target =
      BalancedSupplier := rfl

end S34SlackDefinitionCheck

#print axioms S34SlackDefinitionCheck.balanced_residual_exact
#print axioms S34SlackDefinitionCheck.balanced_good_exact
#print axioms S34SlackDefinitionCheck.balanced_supplier_exact
