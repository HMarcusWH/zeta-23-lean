import GammaMeanExpected
import Zeta23.Step4Compression.Analytic.GWIN.GammaWindow

/- Post-outage, uncompiled consumer of the separate Mathlib-only fixture.
Stage GammaMeanExpected.olean on LEAN_PATH as module GammaMeanExpected. -/
example : GWINQualification.SignedMeanUniform :=
  Zeta23.Step4Compression.Analytic.GWIN.gamma_signed_mean_uniform_eventually

#print axioms Zeta23.Step4Compression.Analytic.GWIN.gamma_signed_mean_uniform_eventually
