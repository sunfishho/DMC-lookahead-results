# Feedback-gain formalization

For the [binary channel paper](../binary_one_step.pdf), see [Binary ZS channel capacities](#binary-zs-channel-capacities) below. The [undecidability paper](../feedback_gain_undecidability.pdf) culminates in [FeedbackGainTheorem.lean](FeedbackGainTheorem.lean).

## Undecidability of feedback gain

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

The checker uses Lean 4.36.0 and compiled Mathlib v4.36.0 at revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. It checks transitive local
imports and audits the requested theorem's axioms. Set `MATHLIB_PROJECT`
to an existing Mathlib checkout or Lake project with that build. Set
`PCP5_ARCHIVE` to the original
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
`pcp5-lean-4.36.patch`. Add `--lean /path/to/lean` if the checker cannot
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

## Checking with Comparator

Run the following from the repository root to build both headline theorems
and replay their proofs with the Lean 4.36.0 Comparator. Set `NANODA` to
the path of a compiled [nanoda 0.4.32](comparator/verification.md).
Comparator uses the con-leche binary bundled with Lean 4.36.0.

```sh
LEAN_PATH=$(python3 -B formalization/build_formalization.py \
  --mathlib-project "$MATHLIB_PROJECT" \
  --archive "$PCP5_ARCHIVE" \
  --work-dir "$WORK_DIR" \
  --target FeedbackGainTheorem \
  --print-lean-path) &&
LEAN_PATH="$LEAN_PATH" NANODA="$NANODA" \
  bash formalization/comparator/verify.sh "$WORK_DIR/comparator"
```

If needed, pass `--lean /path/to/lean` to the build and set `LEAN` to the
same path for the replay. On macOS, append `--inadvisably-no-sandbox` to the
replay command for exports compiled locally from trusted sources. The
[verification record](comparator/verification.md) gives the checker versions,
export hashes, and axiom audit.

## Binary ZS channel capacities

[ZSCapacities.lean](ZSCapacities.lean) formalizes Theorem 1 of
[*Feedback Can Increase Capacity of a DMC with One-Step State Lookahead at the Encoder*](../binary_one_step.pdf).
The state, input, and output are Boolean.
Each use returns either the input or the state, each with probability
one half. The main results are:

- `FeedbackGain.ZS.one_step_capacities` gives the two capacities in bits
  per channel use, $1-h(1/4)$ and $(1-h(1/8))/2$.
- `FeedbackGain.ZS.one_step_feedback_gain` proves the strict comparison.

The proofs use [one- and two-use codes](ZSAchievability.lean), the
[no-feedback converse](ZSNonfeedback.lean), and the
[feedback converse](ZSFeedbackConverse.lean). The delayed-feedback
corollary is outside the scope of these Lean statements.

Lean uses zero-based positions. Lean position `i` corresponds to
`S_{i+1}`, `X_{i+1}`, and `Y_{i+1}` in the paper. For a block of
length `n`, `Policy.closed` excludes the auxiliary state `S_{n+1}`,
which has position `n`. After a history of length `n`, `frontBelief`
describes that state. `OperationalClosed.lean` proves that excluding
the auxiliary state leaves capacity unchanged.

`OperationalZeroSupport.lean` extends the converse to channel rows that have
zero entries. The independent-seed reduction in `OperationalRandomization.lean`
allows private randomness.

To build and audit the binary theorems with an existing Lean 4.36 Mathlib
build, set `MATHLIB_PROJECT`, `WORK_DIR`, and `NANODA` as above and run from the
repository root. This target has no PCP(5) dependency.

```sh
LEAN_PATH=$(python3 -B formalization/build_formalization.py \
  --mathlib-project "$MATHLIB_PROJECT" \
  --work-dir "$WORK_DIR" \
  --target ZSCapacities \
  --audit FeedbackGain.ZS.one_step_capacities \
  --audit FeedbackGain.ZS.one_step_feedback_gain \
  --print-lean-path) &&
COMPARATOR_CONFIG=formalization/comparator/zs.json \
  LEAN_PATH="$LEAN_PATH" NANODA="$NANODA" \
  bash formalization/comparator/verify.sh "$WORK_DIR/zs-comparator"
```

For locally built exports on macOS, append `--inadvisably-no-sandbox` to
the replay command. See the [verification record](comparator/verification.md)
for the checked statements and kernel versions.
