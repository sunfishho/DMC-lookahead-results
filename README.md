# The impact of feedback on capacity with finite state lookahead

This repository contains two results on the effect of noiseless output feedback on the capacity of state-dependent discrete memoryless channels (DMCs) when the encoder knows a finite number of future states.

1. **Feedback can strictly increase capacity.** For the i.i.d. ZS-channel introduced by [Shemuel, Sabag, and Permuter (2024, Section V-A)](https://arxiv.org/pdf/2212.12886#page=13), we determine the capacities with and without feedback when the encoder knows the current state and the next state. We show that feedback strictly increases capacity.
2. **The feedback gain problem is undecidable.** Given the rational transition probabilities of a state-dependent DMC, no algorithm can decide in general whether feedback strictly increases capacity. This holds even when the encoder has one-step state lookahead both with and without feedback. [Paper](feedback_gain_undecidability.pdf) · [LaTeX source](feedback_gain_undecidability.tex)

## Formalization and verification

We formalized both results in Lean 4.36.0 and verified the proofs with Comparator using the nanoda and con-leche kernels.

- [ZS-channel capacities and strict feedback gain](formalization/ZSCapacities.lean)
- [Undecidability of feedback gain](formalization/FeedbackGainTheorem.lean)

See the [build instructions](formalization/README.md) and [Comparator verification record](formalization/comparator/verification.md) for details.
