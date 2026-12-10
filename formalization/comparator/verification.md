# Comparator verification

The challenge states `Rote.undecidable_PFA18` and
`FeedbackGain.undecidable_operational_feedback_gain` using the definitions
from `ChannelUndecidability`. The `sorry` placeholders belong to the challenge
statements. Comparator matches the solution declarations to those statements,
checks their transitive axiom dependencies, and sends the solution export to
con-leche, nanoda, and Lean’s kernel.

The recorded replay used Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`),
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, the con-leche binary
bundled with Lean 4.36.0, and [nanoda 0.4.32][nanoda]. The check ran on macOS
ARM64 with locally built exports and the explicit `--inadvisably-no-sandbox`
option. The bundled nanoda 0.4.17 hit memory pressure during the full replay.
Nanoda 0.4.32 accepted the same export.

| Artifact | SHA-256 |
| --- | --- |
| `DMCChallenge.lean` | `9dad3f0b8047dac95751e759cad34133088b563031327d3c19aabd741e301ce1` |
| Challenge export | `ec8639801d943942719979734e0539a6d731de02a91151587a320833afc51e6a` |
| Solution export | `abb75b0df97d6b98926f36270e4f7e79ab542f3237861564958798b9d5610967` |
| con-leche binary, macOS ARM64 | `58dec62973c706787b42834f720f00b969f9862948bfc2b7ae6582e5fcb36c63` |
| nanoda binary, macOS ARM64 | `0c8eb5b7f3676dbf9fbefb152bd7e0724b0d39d4a239547dfa805422f203477d` |

```text
Running con-leche kernel on solution
con-leche: accepted 36510 declarations (--verified)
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

`ZSChallenge.lean` states the exact one-step capacities in nats and bits
per channel use, the strict feedback gain, and the comparison with the
causal-state capacities. Its challenge declarations are matched against
`ZSCapacities` using `zs.json`.

A clean build reused Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
with Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`).
Comparator replayed the resulting local exports on macOS ARM64 with the
explicit sandbox override, bundled con-leche, and nanoda 0.4.32.

| Artifact | SHA-256 |
| --- | --- |
| `ZSChallenge.lean` | `2f24c573785b62eff7628f193a5726724032e4d9c3a1fc682cffcaa22e582966` |
| Challenge export | `1823516924fed0b5e5c66293c3c433397f8367dff85a6713b706c58c54c83039` |
| Solution export | `6229d9b09bec4f18f404a53c8bb803754dc36291b3339bb2b4fc90189ebe33ef` |

```text
con-leche: accepted 28741 declarations (--verified)
con-leche kernel accepts the solution
nanoda kernel accepts the solution
Lean default kernel accepts the solution
Your solution is okay!

Comparator exit code: 0
```

Lean's axiom audit reported `[propext, Classical.choice, Quot.sound]`
for each of the four solution theorems.
