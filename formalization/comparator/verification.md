# Comparator verification

The challenge states `Rote.undecidable_PFA18` and
`FeedbackGain.undecidable_operational_feedback_gain` using the definitions
from `ChannelUndecidability`. The `sorry` placeholders belong to the challenge
statements. Comparator matches the solution declarations to those statements,
checks their transitive axiom dependencies, and sends the solution export to
con-leche, nanoda, and Lean’s kernel.

The recorded replay for `eps = 2^(-30)` used Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`),
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, the con-leche binary
bundled with Lean 4.36.0, and [nanoda 0.4.32][nanoda]. The check ran on macOS
ARM64 with locally built exports and the explicit `--inadvisably-no-sandbox`
option. The bundled nanoda 0.4.17 hit memory pressure during the full replay.
Nanoda 0.4.32 accepted the same export.

| Artifact | SHA-256 |
| --- | --- |
| `DMCChallenge.lean` | `9dad3f0b8047dac95751e759cad34133088b563031327d3c19aabd741e301ce1` |
| Challenge export | `ec8639801d943942719979734e0539a6d731de02a91151587a320833afc51e6a` |
| Solution export | `17a004946ccc290df8ce9a86c384f066aa80abad6b96147c2d8071d52db72ce1` |
| con-leche binary, macOS ARM64 | `58dec62973c706787b42834f720f00b969f9862948bfc2b7ae6582e5fcb36c63` |
| nanoda binary, macOS ARM64 | `0c8eb5b7f3676dbf9fbefb152bd7e0724b0d39d4a239547dfa805422f203477d` |

```text
Running con-leche kernel on solution
con-leche: accepted 36511 declarations (--verified)
con-leche kernel accepts the solution
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!

Comparator exit code: 0
```

Lean’s `#print axioms` reported `[propext, Classical.choice, Quot.sound]`
for both solution theorems.

A fresh replay alongside the binary paper reproduced both export hashes
above. The rebuild checked 110 pinned PCP(5) modules and 63 local modules.
All three kernels accepted the solution again. The fresh replay used the
nanoda executable identified in the binary replay below.

[nanoda]: https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929

## Binary ZS channel replay

[ZSChallenge.lean](ZSChallenge.lean) states the three results checked against
[ZSCapacities.lean](../ZSCapacities.lean). The challenge imports the channel
and the [operational delay model](../OperationalDelay.lean). Its three
`sorry` placeholders specify the targets and are outside the solution imports.

| Theorem in `FeedbackGain.ZS` | Statement |
| --- | --- |
| `one_step_capacities` | Both exact capacities in Theorem 1, in bits per use |
| `one_step_feedback_gain` | The unit-delay feedback capacity strictly exceeds the no-feedback capacity |
| `one_step_delayed_feedback` | For every integer $d \ge 1$, capacity equals the feedback value at $d=1$ and the no-feedback value at $d \ge 2$ (Corollary 1) |

A clean build checked all 21 local modules in the binary proof. Lean's
`#print axioms` reported exactly `[propext, Classical.choice, Quot.sound]`
for each theorem. The default build and Comparator read the same theorem
list from [zs.json](zs.json).

The replay used Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`),
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, bundled con-leche and
[nanoda 0.4.32][nanoda]. On macOS ARM64, Comparator ran on locally generated
exports with `--inadvisably-no-sandbox`. See the [build and replay commands](../README.md#binary-zs-channel-capacities).

| Artifact | SHA-256 |
| --- | --- |
| `ZSChallenge.lean` | `e1f58f3c74d357c578891bf0e23692b2e84211dffdf9be80040dcf21a9362859` |
| Challenge export | `796da7b53cc03aebd6de7c500cfc003d647495443f02b73f9c0b2691f18becc1` |
| Solution export | `aaafb5978e1e65bccd1a0a2693fd8b7a2ea13ae917666b9cd6e392faf5da66a6` |
| con-leche binary, macOS ARM64 | `58dec62973c706787b42834f720f00b969f9862948bfc2b7ae6582e5fcb36c63` |
| nanoda binary, macOS ARM64 | `ac495bc0a17c400641c14dde1de470a9206b4814afa581f11dc8bb35ef20cc49` |

```text
con-leche: accepted 28597 declarations (--verified)
con-leche kernel accepts the solution
nanoda kernel accepts the solution
Lean default kernel accepts the solution
Your solution is okay!

Comparator exit code: 0
```
