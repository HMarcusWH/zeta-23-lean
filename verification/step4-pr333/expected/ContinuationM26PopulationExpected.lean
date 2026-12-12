import Zeta23.Step4Compression.Weighted.S1.CountingDefinitions

noncomputable section
open Zeta23.Step4Compression.Common
open Zeta23.OPICATerminal.Weighted
open Zeta23.Step4Compression.Weighted.S1
namespace Step4PR333Expected.ContinuationM26Population

def AllowedMass : Prop := MassInf {d | AllowedPrime d}
def AllowedRich : Prop := CountRich {d | AllowedPrime d}
def RichMono : Prop := ∀ {A B : Set Nat.Primes}, A⊆B → CountRich A → CountRich B

end Step4PR333Expected.ContinuationM26Population
