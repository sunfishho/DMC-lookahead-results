# The impact of feedback on capacity with finite state lookahead

Can noiseless output feedback increase capacity when the encoder knows the next channel state one use in advance? The first paper gives an exact answer for a binary channel. The second asks whether the question can be decided algorithmically for an arbitrary state-dependent discrete memoryless channel (DMC).

## Feedback Can Increase Capacity of a DMC with One-Step State Lookahead at the Encoder

Abhiram Gorle, Matthew Ho, Tsachy Weissman

[Paper](binary_one_step.pdf) · [LaTeX source](binary_one_step.tex) · [Lean proofs](formalization/ZSCapacities.lean) · [Verification record](formalization/comparator/verification.md#binary-zs-channel-replay)

For the i.i.d. ZS-channel of [Shemuel, Sabag, and Permuter](https://arxiv.org/pdf/2212.12886v1#page=13), ignoring the states is optimal without feedback. With unit-delay feedback, the rate they achieved is optimal.

| Feedback available to the encoder | Capacity in bits per channel use |
| --- | --- |
| None | $1-h(1/4) \approx 0.18872$ |
| Unit delay | $[1-h(1/8)]/2 \approx 0.22822$ |
| Delay of two or more uses | $1-h(1/4) \approx 0.18872$ |

Here $h$ denotes binary entropy in bits. The [Lean formalization](formalization/README.md#binary-zs-channel-capacities) covers both capacities and the strict gain in Theorem 1, as well as Corollary 1 for every positive integer delay. At delay two, the encoder can use all earlier outputs except the most recent one. Even this much feedback gives no gain.

## On Decidability of Feedback Gains for Capacity with Finite Lookahead for State-Dependent Channels

Matthew Ho, Abhiram Gorle, Tsachy Weissman

[Paper](feedback_gain_undecidability.pdf) · [LaTeX source](feedback_gain_undecidability.tex) · [Lean proof](formalization/FeedbackGainTheorem.lean) · [Verification record](formalization/comparator/verification.md#comparator-verification)

No algorithm can decide in general from a rational channel table whether feedback strictly increases capacity. The result holds even with 21 equiprobable i.i.d. states, 23 inputs, 6 outputs, and strictly positive transition probabilities. The encoder has the same one-step state lookahead with and without feedback.

## Formalization and verification

The proofs use Lean 4.36.0 and Mathlib v4.36.0. The [verification record](formalization/comparator/verification.md) reports the axiom checks and Comparator replays with Lean, con-leche, and nanoda. See the build instructions for the [binary channel](formalization/README.md#binary-zs-channel-capacities) and [undecidability](formalization/README.md#checking-with-an-existing-build).
