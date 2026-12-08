# Exact 642-page companion PDF

Download the [complete companion PDF](https://github.com/HMarcusWH/zeta-23-lean/blob/e95830b45ce0c4d0e0999936e5ac92eaa267a966/publication-transfer/companion/Canonical_Weil_Companion.pdf), or reconstruct it locally from the seven consecutive segments in this directory. The seven files concatenate to the original 4,789,904-byte PDF; expected SHA-256 `d8ac7ed65568b0a90a03ee46a1b51e9c362f43e25b317305aaf0cd2ff23d39b1` and Git blob SHA-1 `57bdf3dddfcb8fa70283686195ee45f216b32c86`.

From a checkout, run `python3 assemble_companion.py` in this directory. The script writes `../Canonical_Weil_Companion.pdf` only after verifying the full file digest. Keep that PDF beside the journal and supplement to activate their printed cross-volume locators. A one-time [GitHub assembly job](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/47437026697) verified the assembled SHA-256 digest and Git blob identity and published the PDF on 4 December 2026.
