# Independent statement comparison

The eight theorems of the library are restated here using nothing but Mathlib, proved from the
library, and [leanprover/comparator](https://github.com/leanprover/comparator) checks that the
statement proved from the library is the restated one. A reader who wants to know what the results
say needs only the challenge and the vocabulary, not the library.

| File | Role |
| --- | --- |
| `Challenge.lean` | The statements, each with the intentional `sorry` of a challenge. **This is the file to read**, with the vocabulary. |
| `Vocabulary/Statements.lean` | The definitions that the statements use, restated under their library names. |
| `Solution.lean` | The same statements, proved by the library theorems. |
| `comparator.json` | The modules, the theorem names and the permitted axioms. |
| `Axioms.lean` | The axiom report of the eight library theorems, checked by `scripts/check_axioms.py`. |

Run `./scripts/run_comparators.sh` from the repository root.
