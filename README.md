# Unconditional Power-Saving 2-Selmer Equidistribution on Thickened Frey Prime Triples, Complete p-Adic Hensel Verification in Lean 4, and the Exact EE_16 Criterion

Paper 13 (thick Frey, v1.2.1) · Leonardo Arzeno (ORCID [0009-0006-0536-4673](https://orcid.org/0009-0006-0536-4673))

Zenodo: version `v1.2.1` [10.5281/zenodo.25455862](https://doi.org/10.5281/zenodo.25455862) ([record](https://zenodo.org/records/25455862)) · previous version `v1.2.0` [10.5281/zenodo.25453197](https://doi.org/10.5281/zenodo.25453197) · `v1.1` [10.5281/zenodo.24844884](https://doi.org/10.5281/zenodo.24844884) · all versions [10.5281/zenodo.24843904](https://doi.org/10.5281/zenodo.24843904).

## Highlights of v1.2.1 (2026-12-20)

- Preserves all five unconditional theorems and five sorry-free Lean 4 modules (`6,269` lines, zero `sorry`) from v1.1.
- **Corrective update to v1.2.0 diagnostic:** Fixes the $j$-invariant prefactor to the exact $j(E^{(n)}) = 64(n^2+2n+4)^3/(n^2(n+2)^2)$ (not $256$), replaces v1.2.0's unproved pointwise lower bound (which fails already at $n = 165, n+2 = 167$, where exact $|\mathrm{LocalSel}_2| = 4$) with exact $\mathbb{F}_2$-Gaussian elimination on the $(r+s)\times(r+s)$ `LocalSel2` system of `ImagensLocaisPadicasFrey.lean` (cross-checked with $0$ mismatches against brute force on all $808$ curves up to $10^4$), showing exact unfiltered mean $|\mathrm{LocalSel}_2(E^{(n)})|$ rising monotonically from $8.9851$ ($10^4$) to $10.2812$ ($5\times 10^5$, $40{,}324$ curves, $\max = 128$, heuristically diverging as a power of $\log X$), alongside the exact Barrier A rough-exponent calibration (`10.5281/zenodo.25453190`).

## Release v1.2.1 files

| File | Bytes | md5 |
|---|---:|---|
| `CriterioEE16.lean` | 38977 | `74f26a9a83317433ca711e9737837c27` |
| `ImagensLocaisPadicasEngrossada.lean` | 120783 | `9886287f61d430e0c786b28df9aa2775` |
| `ImagensLocaisPadicasFrey.lean` | 92707 | `ba515aefbf5dda4edd624ee1aef0a9a3` |
| `Paper13_Unconditional_2Selmer_Equidistribution_Thick_Frey_Padic_Descent.pdf` | 818892 | `1a0b0a192e97ddc911fcac3a2ac3ef04` |
| `Paper13_Unconditional_2Selmer_Equidistribution_Thick_Frey_Padic_Descent.tex` | 53371 | `ddf41854dead3d2484d940d6e105414e` |
| `RigidezEngrossadaQuatroTipos.lean` | 57438 | `de21b553862456add9531072d836f9c9` |
| `TabelaSel2Engrossada.lean` | 33466 | `79c8aab5790ebb1ad80086d31c6cade7` |
| `certifica_paper13.py` | 14324 | `2502797a514293c73a06090cbd750091` |
| `certifica_redei_divergencia.py` | 10505 | `4bcf231c134533bc42fc3d66ef460559` |
| `certifica_redei_divergencia_output.txt` | 3240 | `2b8570320e98e6d61c0509537718404d` |
| `paper13_certificado.json` | 2319 | `07b011c56ffffce5255e1e8bd38359b1` |

## License

`cc-by-4.0`.
