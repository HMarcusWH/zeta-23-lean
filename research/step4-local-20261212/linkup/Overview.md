# What the Encabulator supplies to Step 4

**12 December 2026.** The direct connection is between the unweighted ramp, the discrete prime deficit and the constant mode of the canonical Weil matrix. The central open question is still a bound on an unbounded sequence. These are paper arguments with finite checks. No independent proof of RH, Lean compilation or repository change is claimed.

## Two useful starting points

**Arithmetic.** Read [Deficit §§1–2](Deficit.md) for a proof of the proposition named `MissingPrimeDeficitToLiteralGBridge` at [PR 333](https://github.com/HMarcusWH/zeta-23-lean/pull/333). It takes the complete discrete energy to the real window with the same starting point. The named antecedent is a separate estimate. Deficit §§3–5 explain the square-root correction and give a sharp asymptotic dichotomy.

**Spectral.** Read [Quarter](Quarter.md) for a test using only the constant entry of the full Weil form at apertures $4\log m$. Its arithmetic counterpart asks whether
$$
 \sum_{n\le m^4}\frac{\Lambda(n)}{\sqrt n}\log(m^4/n)\le4m^2
$$
holds throughout $N\le m\le\lceil N^{3/2}\rceil$ for arbitrarily large integers $N$. The finite proof reaches $m=10^{13}$. No continuation from that cutoff is known here. [Matrix](Matrix.md) gives the transformation from the signed ramp, its independent numerical check and the exact reduction from 256 extremal sign cases to two corners on the supplied box.

## The power windows

Let $a=2^{2j}$, $b=2^{3j}$. With the actual signed ramp $G$ use $J_r=\int_a^b[G(x)]_+^r\,dx/x^2$. The [smoothing argument](Quarter.md) proves $J_1<2^{-j}$ for $1\le j\le72$ and $J_2<j$ for $1\le j\le54$ using the [verified height](https://arxiv.org/pdf/2004.09765#page=2). The [separate mean-square argument](Finite.md) reaches 51 and 39. The [cofinal proof](Cofinal.md) shows that the desired upper would suffice along any unbounded sequence of these windows, even with arbitrarily small losses in the exponents. The coverage counterexample in the Encabulator study remains correct for arbitrary nonnegative densities. The stronger conclusion here uses the signed expansion of this specific function.

The source files at the [Encabulator base reference](https://github.com/HMarcusWH/zeta-23-lean/blob/f6471f0e2027e2aaaca1315e0768826ee01e5840/Zeta23/OPICARound6/PrimeDeficit/Source.lean) and [PR head](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/OPICARound6/PrimeDeficit/Source.lean) were byte-identical with Git blob `9b231cba5c67ad6b4e1a59e4c39a4ecf6191f5fa`. The [existing general energy](https://github.com/HMarcusWH/zeta-23-lean/blob/d50f2d2131e7ea8579773dffb3b2b1ada46a4101/Zeta23/OPICATerminal/Analytic/GeneralPositiveEnergyWindow.lean) has density $[f(x)]_+^p x^{-1-p/2}$. Its quadratic specialization uses $f=G$. For the Encabulator's $J_1$ take $p=1$ and $f(x)=G(x)/\sqrt x$ for $x>0$. With $f=G$ the linear density would instead be $[G]_+x^{-3/2}$. A direct proof from the signed series avoids confusing the two normalizations. In particular no pre-existing analytic receiver is silently applied to a different function.

## Which ideas transfer

| Study item | Consequence for this project | What still has to be proved |
|---|---|---|
| Signed prime ramp | Exact discrete bridge, cofinal moment rates and a transfer to the central matrix entry | A small upper on arbitrarily late windows |
| Complementary prime splitting | [Split](Split.md) isolates the additional signed prime statistic with main term zero for selected S1 and S2 | An independent estimate for the residual, with one prime fixed per tolerance |
| Fourier comb | [RotatedComb](RotatedComb.md) shows that direct substitution suppresses the signal. Rotation restores it. [CombEnergy](CombEnergy.md) uses powers of the 116-byte seed. | A phase-energy bound for unbounded powers |
| Spectral enclosure | The two corners suffice on this sign-checked input. The supplied numerical central interval contains a second enclosure of width $10^{-68}$. | Control as the aperture grows. The central entry is not the least eigenvalue. |
| Quasi-RH | The [OpenAI scope note](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/docs/003.md) records the $7/8$ boundary. Even if admitted, it allows the interval $(1/2,7/8]$. | A sharper scalar reserve in one lemma alone leaves the boundary unchanged. |
| LP and search | Positive proportional columns and quotient routing can accelerate finite witness search under their stated conditions. | Neither experiment proves growth control for the prime sum or the signed Weil pairing. |

The full geometric construction remains an attributed arithmetic route. The selected character-weighted obligations and the literal unweighted deficit are different targets. These calculations do not certify the earlier geometric inputs or reduce the counted Lean dependencies by themselves.

## Sources

The matrix box and the comb case parameters and half-weights refer to the [Encabulator revision](https://github.com/HMarcusWH/Riemann-Encabulator-2/tree/17da209ab139cbec3857474d0581d849d62e5606).

The [previous proof collection](../research/README.md) supplies the Cayley, Packet and Aperture conventions. The new fourth-power proof uses this collection's central-entry identity and positive averaging argument independently of the earlier mixed-pairing criterion. Sources are linked in the corresponding chapters. No claim of historical priority is made.
