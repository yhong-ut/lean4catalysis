# lean4catalysis

`lean4catalysis` is a Lean 4 library for formalizing claims from
heterogeneous and multiphase catalysis papers. It combines typed physical
quantities, finite surface and reaction models, microkinetic interfaces, and
source-aware evidence records.

The project is a development release. The reusable library is close to a
foundation release, while the first complete paper formalization is still in
progress. See [`ROADMAP.md`](ROADMAP.md) for the release gates and current
paper-case-study status.

Generated API documentation is published at the
[lean4catalysis documentation site](https://yhong-ut.github.io/lean4catalysis/docs/).

## Scope

The current implementation covers the following areas.

- Dimensional quantities and unit conversions
- Species, phases, molecular graphs, stoichiometry, and conservation
- Finite site graphs, occupancy, adsorption, desorption, diffusion,
  spillover, and vacancy transitions
- Elementary-step paths and a bounded CO-oxidation adapter
- Rate laws, detailed balance, dimensional Arrhenius wrappers, and supplied
  differentiable ODE trajectories
- Measurements, uncertainty intervals, characterization, spectroscopy,
  computational evidence, fitted parameters, and paper-claim status

The first paper-facing candidate is Haruta et al. (1987), supported by a
bounded CO-oxidation model. Its current record deliberately contains only
source-located abstract-level data and does not treat the paper as fully
formalized. Missing conversion, particle-size, turnover, blank-control,
spectral, and computational records remain open work.

## Build and test

The repository pins the Lean toolchain in [`lean-toolchain`](lean-toolchain)
and the dependency revisions in [`lake-manifest.json`](lake-manifest.json).
With Lean and Lake available, run:

```sh
lake build
```

The default build includes the library and the regression and AxiomAudit test
modules. The AxiomAudit output is expected to list the current logical kernel
assumptions for selected paper-facing theorems.

## Using the library

Import the umbrella module in a Lean file.

```lean
import Lean4catalysis

#check Lean4Catalysis.Foundations.Units.Unit
#check Lean4Catalysis.Catalysis.COOxidation.atomInvariant_conserved
```

The source tree is organized by layer.

| Directory | Contents |
| --- | --- |
| `Lean4catalysis/Foundations` | Units, chemistry types, graphs, stoichiometry, and reaction networks |
| `Lean4catalysis/Catalysis` | Surface states, elementary steps, spillover, defects, and paper adapters |
| `Lean4catalysis/PhysicalChemistry` | Thermodynamics, kinetics, detailed balance, and microkinetics |
| `Lean4catalysis/Evidence` | Assumptions, claims, measurements, characterization, spectra, and provenance |
| `Tests` | Regression checks and the selected-theorem AxiomAudit |

## Evidence discipline

Paper-facing numbers are represented as dimensional measurements or intervals
with a source kind and source locator. The source kinds are `paper`,
`citation`, `theory`, `computation`, `derived`, and `unknown`. A measured or
simulated value is not promoted to a theorem automatically. Spectral and
characterization interpretations retain their processing notes, confidence,
and claim links.

Claims are marked as proved, assumed, reported, fitted, hypothetical, or
outside the formal scope. A paper's use of the word *catalyst* does not by
itself establish a formal catalytic classification. Reaction audits record
missing controls as `unreported`.

## Current limitations

The following items are intentionally outside the current foundation scope.

- Full-paper transcription for the Haruta candidate has not been completed.
- Continuous-time ODE existence, uniqueness, and positivity theorems are not
  implemented.
- Instrument physics, peak-fitting algorithms, and validated chemical peak
  assignments are represented as evidence metadata rather than proved models.
- Broader element-specific valence rules and richer lateral-interaction models
  remain future work.
- The package metadata names `yhong-ut` as the author and uses the
  Apache-2.0 license. A publication tag still requires a final maintainer
  review of those metadata.

## Project status

The current implementation position is Phase 5, with the evidence
infrastructure from Phase 6 in place. A foundation release can be made after
the final metadata review and release-note gates are closed. A
first paper formalization release additionally requires a selected anchor
paper, a complete reaction audit, source-grounded measurements and
characterization, linked spectra or an explicit no-spectrum record, and a
final assumption and AxiomAudit review.
