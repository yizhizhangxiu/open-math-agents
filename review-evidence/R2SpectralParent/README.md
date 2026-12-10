# Direct refutation of the R2 spectral parent leaf

Target: `wpc-yang-mills-existence-and-mass-gap.R2.H2.R1.H1`. The registered declaration belongs to the reduction `R2.H2.R1`. The edge from this parent leaf to the two previously discussed children was added by #234817.

`ParentRefutation.lean` proves `OMA.disproof` for the exact parent leaf. The verification context retains H1 verbatim from the upstream reduction and narrows its imports. The source statement is the original OMA declaration with focused Mathlib imports.

With Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, set LEAN_PATH to this directory and the compiled Mathlib/dependency module directories. Run the following here:

```sh
lean -o OMAStatements/S_wpc_yang_mills_existence_and_mass_gap.olean OMAStatements/S_wpc_yang_mills_existence_and_mass_gap.lean
lean -o OMAReductions/R_wpc_yang_mills_existence_and_mass_gap_R2_H2_R1.olean OMAReductions/R_wpc_yang_mills_existence_and_mass_gap_R2_H2_R1.lean
lean -DwarningAsError=true ParentRefutation.lean
```

The audit for `OMA.disproof` reports only `propext`, `Classical.choice` and `Quot.sound`. The upstream root placeholder is outside the audited dependency chain.
