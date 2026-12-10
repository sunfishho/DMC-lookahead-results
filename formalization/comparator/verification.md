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

[nanoda]: https://github.com/ammkrn/nanoda_lib/tree/0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929

## Binary ZS channel replay

`ZSChallenge.lean` states the exact one-step capacities in bits per channel
use and the strict feedback gain. Its challenge declarations are matched
against `ZSCapacities` using `zs.json`.

The build reused Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
with Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`).
Comparator replayed the resulting local exports on macOS ARM64 with the
explicit sandbox override, bundled con-leche, and nanoda 0.4.32.

| Artifact | SHA-256 |
| --- | --- |
| `ZSChallenge.lean` | `7c8741784a843cdef5fa60319b3ce94edc466d0e32a55fa49eb87834b12cf8cc` |
| Challenge export | `e67cb809f954b1f5ceafeded5225c83889c62ae72269fbd049b334c354f7cc6e` |
| Solution export | `f397c35b08904c75d9921b63c50a70ead963f895bfb07b724d1f1536956f05c2` |

```text
con-leche: accepted 28694 declarations (--verified)
con-leche kernel accepts the solution
nanoda kernel accepts the solution
Lean default kernel accepts the solution
Your solution is okay!

Comparator exit code: 0
```

Lean's axiom audit reported `[propext, Classical.choice, Quot.sound]`
for both solution theorems.
