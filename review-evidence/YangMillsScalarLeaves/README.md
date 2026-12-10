# Lean proofs for four historical Yang–Mills leaves

This bundle verifies the exact hypothesis types at the historical heads of the two pending reductions for Wightman reconstruction and the operator-product expansion (OPE). [Reconstruction PR #227008](https://github.com/lefttosolve2/open-math-agents/pull/227008) · [OPE PR #226952](https://github.com/lefttosolve2/open-math-agents/pull/226952)

| Leaf | Historical hypothesis | Lean proof |
| --- | --- | --- |
| 05 | `OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H2_R1.H1` | [`ArchiveWilson.leaf05`](CommonModel.lean#L33) |
| 06 | `OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H2_R1.H2` | [`ArchiveWilson.leaf06`](CommonModel.lean#L36) |
| 07 | `OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H3_R1.H1` | [`solve_H1_zero_coefficients`](ZeroCoefficients.lean#L15) |
| 08 | `OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H3_R1.H2` | [`ArchiveWilson.leaf08`](CommonModel.lean#L39) |

The common model for 05, 06 and 08 takes a regular Wilson family and replaces its insertions by scalar constants. The periodic Riemann sum tends to the smeared continuum integral at each suitable fixed volume, and the resulting constant sequence converges as the volume tends to infinity. The one-dimensional theory on `ℂ` satisfies W0–W3 and has faithful scalar labels and nonzero field operators. The OPE uses one unit channel. Leaf 07 uses zero coefficients while preserving the hierarchy's other fields. [Wilson limits](WilsonLimit.lean) · [Wightman theory](ScalarTheory.lean) · [OPE](UnitChannel.lean)

The first three pillars and the equivalence `Before ↔ Last` are checked in `CommonModel.lean`. Here `Before` is the hierarchy existence goal `R1.H2.R2.H2`, and `Last` is its fourth pillar `R1.H2.R2.H2.R1.H4`. The model has a vanishing two-point trace and fails the positive short-distance-amplitude test. Full hierarchy existence with that test, and the curvature, stress-tensor and mass-gap parts of the root problem, remain outside these results. [Hierarchy equivalence](CommonModel.lean#L42) · [Four-pillar reduction #209153](https://github.com/lefttosolve2/open-math-agents/pull/209153)

## Reproduce

Use Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The following formal-conjectures revision pins both. In PowerShell on Windows, use `python` if the Python 3 executable is named that way.

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git
cd formal-conjectures
git checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
lake env python3 /absolute/path/to/evidence/verify.py
```

The script checks source hashes, compiles the 19 modules in dependency order and runs `Audit.lean`. The 19 inputs were copied byte for byte from the completed local build. The manifest records their SHA-256 hashes, the six original Git blobs, and the prior axiom output for the 16 declarations checked by the bundled audit. All dependencies are within `propext`, `Classical.choice`, and `Quot.sound`. The original root statement retains its historical placeholder, which is outside the audited dependency chain. [Source and audit manifest](verified-sources.json) · [Audit file](Audit.lean)

Historical statement and reduction sources are from `lefttosolve2/open-math-agents` with original attribution. `Reference/CompactGauge.lean` retains the credit to @JingyuanZhao. [License](LICENSE) · [Notice](NOTICE)
