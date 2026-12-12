# Epimorphisms with one fixed kernel

The development works with actual additive subgroups of pairs of finitely supported rational vectors. An input Reln is a binary relation on the natural numbers. The groups are constructed at one prime and all group maps are additive homomorphisms. All declarations are in namespace OnePrime.

Start with [EpiMain.lean](EpiMain.lean). The theorem prescribed_reduction chooses a single p-adic scalar for the entire family. For each proper profile it gives continuous injective subgroup codes, proves countability, infinitude, torsion-freeness and the prescribed height type, and identifies the two surjection tests. A finite entry of a profile is some k and an infinite entry is none.

| Part of the proof | Lean modules | Audited declarations |
| --- | --- | --- |
| Scalar and polynomial comparison | [EpiPrime.lean](EpiPrime.lean) | `key_exists`, `vanishes`, `approx`, `approximate_any` |
| Scalar and polynomial comparison | [EpiCompare.lean](EpiCompare.lean) | `evaluate`, `read_packet` |
| Rational operators and p-adic signal | [EpiFrame.lean](EpiFrame.lean) | `push_mem`, `lift_nonzero`, `Matrix.child` |
| Rational operators and p-adic signal | [EpiSignal.lean](EpiSignal.lean) | `signal_at`, `signal_natural`, `signal_scale`, `signal_top` |
| Rational operators and p-adic signal | [EpiGroup.lean](EpiGroup.lean) | `phi_int`, `phi_base`, `phi_mark` |
| Divisibility and type | [EpiPowers.lean](EpiPowers.lean) | `phi_injective`, `p_power`, `finite_height`, `away`, `contract` |
| Divisibility and type | [EpiProfile.lean](EpiProfile.lean) | `bound_scale`, `entry`, `eventually_usable`, `usable_test` |
| Divisibility and type | [EpiType.lean](EpiType.lean) | `away_test`, `homogeneous` |
| Lifting and recovery | [EpiTransport.lean](EpiTransport.lean) | `repair`, `send_constant`, `send_surjective` |
| Lifting and recovery | [EpiContinuity.lean](EpiContinuity.lean) | `carry`, `read_row`, `read_base` |
| Lifting and recovery | [EpiDensity.lean](EpiDensity.lean) | `dense_bases`, `invisible`, `reached` |
| Tuple tree and extraction | [EpiTuples.lean](EpiTuples.lean) | `match_table`, `recover_edges`, `climb` |
| Tuple tree and extraction | [EpiChains.lean](EpiChains.lean) | `respects_extend`, `extend_tip`, `extend_onto` |
| Tuple tree and extraction | [EpiPath.lean](EpiPath.lean) | `follow`, `no_extra`, `extract` |
| Quantification over actual homomorphisms | [EpiReduction.lean](EpiReduction.lean) | `model_countable`, `model_infinite`, `model_torsion_free`, `reduction`, `one_prime` |
| Quantification over actual homomorphisms | [EpiMonic.lean](EpiMonic.lean) | `pure_send`, `monic_extract`, `same_direction`, `no_section` |
| Triangular differences | [EpiBasis.lean](EpiBasis.lean) | `Differences.reflect`, `Differences.injective`, `Differences.onto_kernel` |
| Reindexing surviving chains | [EpiSlots.lean](EpiSlots.lean) | `rep_image`, `rep_real`, `slots_infinite` |
| Reindexing surviving chains | [EpiPlaces.lean](EpiPlaces.lean) | `pos_injective`, `all_places`, `left_path` |
| Reindexing surviving chains | [EpiPartners.lean](EpiPartners.lean) | `same_image`, `end_pair`, `earlier_ancestor` |
| Identification of the full kernel | [EpiChainSignals.lean](EpiChainSignals.lean) | `weigh_diff`, `parent_diff`, `signal_diff` |
| Identification of the full kernel | [EpiKernel.lean](EpiKernel.lean) | `Differences.both_onto`, `both_mem`, `uniformKernel`, `fixed_kernel` |
| Identification of the full kernel | [EpiPure.lean](EpiPure.lean) | `pure_kernel`, `common_type` |
| Topology and fixed source | [EpiCodes.lean](EpiCodes.lean) | `code_continuous`, `inclusion_rigid`, `code_injective` |
| Topology and fixed source | [EpiMain.lean](EpiMain.lean) | `prescribed_reduction`, `prescribed_source`, `never_split` |

The full coefficient ring in the homomorphism description, the external completeness theorems, the effective retraction onto branch spaces and the compact duality consequences are proved or cited in the [paper](../paper.pdf). In the Lean sources tuples are in reverse chronological order. The formal chains allow trailing unused tape entries. Each finite word still has countably infinitely many copies.

## Reproduction

The toolchain is Lean 4.19.0. The Lake configuration pins mathlib to the commit for v4.19.0. From this directory, with Lean installed through elan and Python 3.10 or later, run

```sh
lake update
lake exe cache get
lake build
lake env python verify.py
```

The final command rebuilds every local module in a fresh object directory with warnings as errors, records SHA-256 hashes and checks the axioms reported for 81 declarations. The [record](verification.txt) allows only propositional extensionality, classical choice and quotient soundness. Neither a prebuilt project object nor an additional mathematical axiom is needed.

