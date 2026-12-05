# Exact 642-page companion PDF

The full companion is preserved here as seven consecutive binary segments, without any change to its contents. This transfer format avoids a connector request-size limit. The seven files concatenate to the original 4,789,904-byte PDF; expected SHA-256 `d8ac7ed65568b0a90a03ee46a1b51e9c362f43e25b317305aaf0cd2ff23d39b1` and Git blob SHA-1 `57bdf3dddfcb8fa70283686195ee45f216b32c86`.

From a checkout, run `python3 assemble_companion.py` in this directory. The script writes `../Canonical_Weil_Companion.pdf` only after verifying the full file digest. Keep that PDF beside the journal and supplement to activate their printed cross-volume locators. A one-time [GitHub assembly job](https://github.com/HMarcusWH/zeta-23-lean/actions/runs/47437026697) is separately checking the identical byte sequence; its completion is not required for local reconstruction.
