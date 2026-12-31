# Statement catalogue

The principal declarations are checked by [Audit.lean](lean/Audit.lean).
The catalogue records the scope of the conditional proofs.

| Result | Formal statement or conclusion | Lean declarations |
| --- | --- | --- |
| Theorem 1.1 | The first-signature criterion for the specified compact multiplicity spaces and their dominant changes. | [Theorem 1.1 and its pairwise form](lean/Upq/Main.lean) |
| Theorem 1.3 | The normalized right cohomological induction presentation by a weakly fair character. The stated variants specify the degree, roots, characters, spectrum, and realized image. | [Theorem 1.3 and its eight forms](lean/Upq/Aq/Main.lean) |
| Lemma 30.1 | The enlargement used in the weakly fair character argument, within the hypotheses in its formal statement. | [Lemma 30.1](lean/Upq/Aq/StableMultiplicity.lean) |
| Corollary 1.4 | The deduction from the first-signature criterion and the weakly fair character presentation. | [Corollary 1.4](lean/Upq.lean) |

See the [proof notes](docs/blueprint/Continuation.md), the [admitted results and references](docs/knowledge/paper/admissions.md), and the
[dependencies of the principal results](docs/knowledge/paper/dependence.md).
