# External assumptions

The Lean proofs of Theorem 1.1 and Theorem 1.3 use 27 and 31 external
declarations, respectively. Twenty occur in both lists. Corollary 1.4 uses
their union of 38 declarations. The counts omit the standard logical axioms
`propext`, `Classical.choice`, and ``uot.sound`.

- [Theorem 1.1](Assumptions.md) records the assumptions for the signature criterion.
- [Theorem 1.3 and Corollary 1.4](CharacterInduction.md) record the assumptions for the character presentation.
- [Oscillator representation](Oscillator.md) and [principal series](PrincipalSeries.md) describe the corresponding representation-theoretic inputs.
- The [Lean report](../../../lean/verification/dependencies.txt) records the transitive axioms of the checked declarations.
