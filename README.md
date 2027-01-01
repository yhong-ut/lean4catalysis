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
- Elementary-step paths, bounded CO oxidation, and finite surface-capacity
  bounds
- A typed one-site CO/O/CO₂ gas-surface adapter for adsorption, desorption, and
  bounded surface oxidation, plus graph diffusion entry points
- Rate laws, detailed balance, dimensional Arrhenius wrappers, and supplied
  differentiable ODE trajectories
- Reaction-audit records for catalyst identity, catalyst role, and core
  control experiments
- Mechanism records with phase and site assumptions, claim links, measurements,
  uncertainty intervals, characterization, spectroscopy, computational
  evidence, fitted parameters, and paper-claim status

The provisional first paper anchor is Haruta et al. (1987), supported by a
bounded CO-oxidation model. Its record deliberately contains only
source-located abstract-level data. The catalyst-free, support-only, and
substrate-only controls are recorded as `unreported` when the accessible
source does not provide a result. The formal catalytic classification remains
`undetermined`. The bounded forward-and-reverse surface path is a proved
model-derived claim, not a complete transcription of the paper's mechanism.
Missing conversion, particle-size, turnover, spectral, and computational
records remain open work.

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
#check Lean4Catalysis.Catalysis.COOxidation.boundedSurfaceMechanism_restores_state
#check Lean4Catalysis.Catalysis.COOxidation.capacityBound
```

The source tree is organized by layer.

| Directory | Contents |
| --- | --- |
| `Lean4catalysis/Foundations` | Units, chemistry types, graphs, stoichiometry, and reaction networks |
| `Lean4catalysis/Catalysis` | Surface states, elementary steps, spillover, defects, and paper adapters |
| `Lean4catalysis/PhysicalChemistry` | Thermodynamics, kinetics, detailed balance, and microkinetics |
| `Lean4catalysis/Evidence` | Assumptions, claims, measurements, characterization, spectra, and provenance |
| `Tests` | Regression checks and the selected-theorem AxiomAudit |

## Paper review workflow

Each paper adapter follows the same staged review.

1. Record whether the reported conversion is catalytic, stoichiometric, mixed,
   or still undetermined. Record the proposed catalyst role and the
   catalyst-free, support-only, and substrate-only controls.
2. Define the phases, site assumptions, mechanism domain, and model limits.
3. Record assumptions, measurements, characterization, spectra, computations,
   and fitted parameters with source provenance and processing notes.
4. Prove only the consequences of the encoded model, such as conservation,
   valid paths, capacity bounds, and state restoration.
5. Link each model and evidence record to the relevant paper claim, then keep
   reported, fitted, assumed, hypothetical, and proved statuses distinct.
   Every link also retains a nonempty review note.

An `unreported` control result is a recorded absence of source information. It
does not count as a negative control and cannot pass the catalytic
classification gate. The catalytic classification gate also requires the
reaction audit itself to be complete before it evaluates turnover,
non-consumption, and the negative blank result.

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
