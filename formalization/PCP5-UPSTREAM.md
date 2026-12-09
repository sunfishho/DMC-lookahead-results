# Corrected five-pair PCP foundation

The upstream Lean development is Vesa Halava's
[Lean Formalization of PCP(5) Undecidability](https://doi.org/10.5281/zenodo.24778217),
version 1.0.0, distributed under CC BY 4.0. It accompanies
[*A detailed verification of Neary's PCP(5) construction*](https://arxiv.org/abs/2611.29559v2).
It checks the corrected five-tile reduction, including Rote's longer closing
tile and the repaired cyclic-tag counter-doubling pass.

The local patch supports replay with Lean 4.36.0 and the already compiled
Mathlib revision used in this project. It changes compatibility details of the
proofs, such as renamed lemmas and explicit reductions through congruences.
The ZIP remains an external dependency pinned by its hash.

With an existing Lake project containing this Mathlib build, run from the
repository root:

```sh
curl -fL https://zenodo.org/api/records/24778217/files/lean-pcp5-main.zip/content \
  -o /tmp/lean-pcp5-main.zip
python3 formalization/build_pcp5.py \
  --archive /tmp/lean-pcp5-main.zip \
  --mathlib-project /path/to/existing/mathlib-project \
  --work-dir /tmp/feedback-pcp5
```

The script prints the compiled object directory on standard output after
checking Halava's two public theorems and auditing their axiom dependencies.
Add that directory to the Lean search path along with the same Mathlib build
to check `TagHalting.lean` and the downstream modules. Downloading can be
omitted if the pinned archive is already available.
