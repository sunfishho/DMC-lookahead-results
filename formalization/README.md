# Feedback-gain formalization

The proof starts with [Rote's strict-cutpoint Theorem 1(c)](https://doi.org/10.4230/LIPIcs.MFCS.2025.86)
and uses it for the six-output channel construction. The source instances
use the repaired binary PCP(5) compiler in [Vesa Halava's companion
formalization](https://doi.org/10.5281/zenodo.24778217), with the forced
closing tile converted to a forced starting tile.

The final theorem rules out a total computable Boolean decider given an
exact rational transition table. The channel has 21 i.i.d. uniform states,
23 inputs, and 6 outputs, and all transition probabilities are positive.
Both capacities use the same one-step state lookahead. They are defined
operationally through finite codes with vanishing average error, in nats
per use. `OperationalRandomization.lean` separately shows that allowing
finite randomization preserves both operational capacities.

- `RestrictedPCPUnconditional.lean` reduces Mathlib's halting problem to
  forced-start PCP.
- `RoteEncoding.lean` and `RotePCPMatrix.lean` encode PCP as a rational
  matrix-product score. `BinaryAlphabet.lean` and `RoteBinaryMatrix.lean`
  replace four matrices by two on sixteen coordinates, including the
  behavior of unfinished binary words.
- `RotePadding.lean` adds two coordinates and shifts by the uniform
  distribution, yielding positive column-stochastic matrices while taking
  a positive score to strict acceptance above `1/18`.
- `RoteComputable.lean` proves the full PCP-to-PFA map is primitive recursive.
  `RoteTheorem.lean` composes it with the halting reduction.
- `RoteWeakTheorem.lean` also establishes the weak cutpoint variant and
  both variants allowing the empty word. Its construction shows that the
  relevant scores cannot equal the cutpoint.
- `MatrixToChannelComputable.lean` gives the effective rational
  matrix-to-channel construction. `ChannelUndecidability.lean` states the
  reduction for operational capacity, separating the capacity characterization
  from the source undecidability theorem.
- `CapacityCharacterization.lean` combines the operational achievability and
  converse bounds. `FeedbackGainTheorem.lean` combines the characterization
  with Rote's theorem.

## Checking with an existing build

The checker uses an existing Lake project with compiled Mathlib at revision
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7` and Lean 4.24.0. It checks
transitive local imports, replays the dependency against that build, and
audits the requested theorem's axioms. Set `MATHLIB_PROJECT` to the path
of the existing project and `PCP5_ARCHIVE` to the original
[`lean-pcp5-main.zip`](https://zenodo.org/records/24778217) from Zenodo.
Run the following command from the repository root.

```sh
python3 -B formalization/build_formalization.py \
  --mathlib-project "$MATHLIB_PROJECT" \
  --archive "$PCP5_ARCHIVE" \
  --work-dir "$WORK_DIR" \
  --target RoteTheorem \
  --audit Rote.undecidable_PFA18
```

`WORK_DIR` is a writable directory for generated files. The checker
verifies the archive checksum and applies the tracked backport patch
`pcp5-lean-4.24.patch`. Add `--lean /path/to/lean` if the checker cannot
locate the existing toolchain through Elan. A previously checked PCP(5)
library can be reused by passing `--pcp5-build /path/to/pcp/lib` in place
of `--archive`. For work on the rational reduction alone, select
`--target RoteComputable --audit Rote.undecidable_PFA18_of_restrictedPCP`
and omit the PCP(5) archive.

To check the complete feedback-capacity result, run the same command with
`--target FeedbackGainTheorem` and omit the explicit `--audit` option.
That target audits both `Rote.undecidable_PFA18` and
`FeedbackGain.undecidable_operational_feedback_gain`.
Use `--target RoteWeakTheorem` to check all four cutpoint and word variants
of Rote's theorem together.

The pinned archive was replayed from source, and the complete local
dependency graph was rebuilt against the existing Mathlib cache. Lean's
axiom reports for both headline theorems list only `propext`,
`Classical.choice`, and `Quot.sound`.
