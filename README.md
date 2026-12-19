# The impact of feedback on capacity with finite state lookahead

Can noiseless output feedback increase capacity when the encoder knows the next channel state one use in advance? We analyze a specific binary channel and compute that feedback does increase capacity with lookahead one. We also show that answering the question of whether or not feedback increases channel capacity with lookahead one for a state-dependent discrete memoryless channel is in general undecidable.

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

## On Undecidability of Feedback Gains for Capacity with Finite Lookahead for State-Dependent Channels

Matthew Ho, Abhiram Gorle, Tsachy Weissman

[Paper](feedback_gain_undecidability.pdf) · [LaTeX source](feedback_gain_undecidability.tex) · [Lean proof](formalization/FeedbackGainTheorem.lean) · [Verification record](formalization/comparator/verification.md#comparator-verification)

We show that it is undecidable whether noiseless output feedback strictly increases the capacity of a state-dependent discrete memoryless channel with i.i.d. states. In both cases, the encoder observes all past states, the current state, and the next state. We prove this by reducing the emptiness problem for probabilistic finite automata to the feedback gain problem.

## Formalization and verification

The proofs use Lean 4.36.0 and Mathlib v4.36.0. The [verification record](formalization/comparator/verification.md) reports the axiom checks and Comparator replays with Lean, con-leche, and nanoda. See the build instructions for the [binary channel capacity calculations](formalization/README.md#binary-zs-channel-capacities) and the [undecidability proof](formalization/README.md#checking-with-an-existing-build).
