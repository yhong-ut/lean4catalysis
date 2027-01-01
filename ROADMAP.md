# Roadmap for Lean formalization of multiphase catalysis papers

## Objective

The primary goal is to formalize claims made in heterogeneous and
multiphase catalysis papers. Each case study should make the paper's
assumptions, model, input data, derived results, and evidence explicit.
Lean should verify the mathematical consequences of the stated model and
make unsupported steps visible.

The library is a reusable foundation for those case studies. It is not
intended to reproduce an entire chemistry textbook before a paper can be
formalized.

## Scope and non-goals

The initial scope covers gas-solid, liquid-solid, and gas-liquid-solid
reaction systems with finite or finitely represented site networks. The
first case studies should focus on adsorption, surface reaction, diffusion,
spillover, microkinetic mechanisms, and the characterization evidence used to
support them. Spectroscopy and other characterization methods are part of the
paper-facing evidence layer even when their instrument physics is outside the
formal model.

The first release does not need to prove the physical correctness of DFT,
the Schrödinger equation, or an experimental instrument. DFT outputs and
measurements enter as explicitly labelled inputs with units, provenance, and
uncertainty. Provenance distinguishes a primary paper, a cited source, a
theoretical result, a computation, and a model-derived result. Quantum
chemistry can later provide a stronger source for those inputs.

## Formalization discipline

Every paper claim is classified as one of the following.

- A mathematical definition
- A physical assumption
- A theorem derived from definitions and assumptions
- A numerical, experimental, or computational input
- An evidence record or a hypothesis

Theorems must not silently use empirical claims. Numerical quantities must
carry units and a source. Approximate values should be represented by an
interval or an explicitly documented tolerance instead of an exact equality.
Spectral peaks, phase assignments, and other characterization interpretations
must remain linked to their source kind, locator, processing assumptions,
uncertainty, and confidence level.

## Architecture

The dependency direction is:

```text
Evidence and paper adapters
        ↓
Mechanisms and microkinetics
        ↓
Multiphase surface models
        ↓
Thermodynamics and physical quantities
        ↓
Stoichiometry, finite graphs, multisets, and analysis
```

Quantum chemistry is an optional input backend. It may depend on the lower
layers, but the catalytic mechanism library must not depend on a complete
quantum chemistry implementation.

## Current implementation position

The active delivery phase is **Phase 5 — Paper adapters and formal case
studies**, supported by the evidence work in **Phase 6**.

- **Phase 0** is substantially implemented. Builds, CI, regression tests,
  assumption ledgers, typed claim statuses, citation fields, and AxiomAudit are
  present. The Haruta DOI citation is recorded, while broader source
  cross-checking remains pending. Copyright, author metadata, and the
  header-style linter are now configured for the Apache-2.0 foundation release.
- **Phase 1** is implemented for the current finite-dimensional scope. Units,
  isotopes, molecular graphs, weighted graph invariants, and optional H/C/O
  valence conventions are available. Broader element-specific chemistry is
  still limited.
- **Phase 2** has graph-based occupancy, adsorption, diffusion, spillover,
  vacancy, defect, and capacity-preservation transitions. Lateral interactions
  and richer site requirements remain future work.
- **Phase 3** has a generic elementary-step runner, path bridges, barriers,
  and a bounded CO oxidation adapter. Full mechanism equivalence, cycle, and
  intermediate-necessity results are incomplete.
- **Phase 4** has rate laws, detailed balance, dimensional Arrhenius wrappers,
  discrete Euler positivity, and a supplied differentiable `ODESolution`
  interface. ODE existence, uniqueness, and continuous-time positivity are
  still outside the current model.
- **Phase 5** has the CO oxidation claim bundle and a paper case-study
  container. A verified shortlist of classic papers is documented below, and
  the Haruta 1987 candidate now has a DOI-backed citation, one abstract-derived
measurement, one characterization record, and measurement and characterization
  claim links in code. Paper, citation, theoretical, computational, and
  model-derived source kinds are now explicit in evidence records and claims.
  Full-paper measured inputs and spectral evidence remain to be transcribed.
- **Phase 6** has measurement, characterization, spectroscopy, computational,
  fitted-parameter, and claim-status records. Instrument models, peak fitting,
  validated chemical assignments, and sensitivity reports remain incomplete.
- **Phase 7** is optional and has not started as a required dependency.

## Release plan and current distance

There are two useful release targets. The first is a reusable library release.
The second is the first paper formalization release. The library release does
not claim that a paper has been completely formalized, and a paper release
must not be declared complete merely because the library builds.

### Foundation release

The current package version in `lakefile.toml` is `0.1.0`. A foundation
release at that version can contain the reusable Lean core, the evidence
records, and the bounded CO-oxidation adapter. Its gates are as follows.

| Gate | Status | Remaining work |
| --- | --- | --- |
| Clean library and test build | met | `lake build` passes in the current checkout |
| Regression tests and AxiomAudit | met | The remaining output is the expected kernel-axiom report |
| Typed units, transitions, claims, and evidence APIs | met for the current scope | Broader chemistry and richer instrument models remain future work |
| Reproducible CI configuration | met | Keep the locked toolchain and dependency revisions unchanged for the release |
| User-facing documentation | met for current scope | `README.md` now contains setup, module map, examples, evidence rules, and known limitations |
| License and author metadata | met for current scope | `LICENSE` uses Apache-2.0, package metadata names `yhong-ut`, and the header linter is enabled |
| Release notes and version tag | partial | `README.md` and `CHANGELOG.md` record the supported scope and known gaps; create the version tag after final maintainer review |

This puts the foundation release close to a publishable state. The remaining
work is release hygiene and documentation rather than a new chemistry theorem.

### First paper formalization release

The first paper release starts after an anchor paper is selected and its
source set is frozen. The following gates are required for that release.

| Gate | Current state | Blocking item |
| --- | --- | --- |
| Anchor paper and source set | Haruta 1987 is the provisional anchor | Freeze the full source set and record the primary source, citations, and any theory or computation sources used |
| Reaction audit | Partially recorded | Complete catalyst-free, support-only, substrate-only, turnover, stability, and non-consumption controls, preserving `unreported` where the sources provide no result |
| Mechanism and phase model | Bounded CO oxidation adapter exists | Transcribe the paper's relevant mechanism, phases, site assumptions, and domains into the paper adapter |
| Main measured inputs | One abstract-derived temperature and one preparation observation | Add source-located conversion, particle-size or dispersion, conditions, and other numbers used by the formal claims |
| Characterization and spectroscopy | Infrastructure exists, Haruta spectra are empty | Record every reported method or explicitly document that the selected source reports no spectrum; link observations and assignments to claims |
| Computational and fitted evidence | Infrastructure exists, Haruta records are empty | Add only cited computations or fits, including software or method metadata and uncertainty intervals |
| Formal conclusions | Core conservation theorems compile | Prove the selected paper's main model-derived conclusions and mark empirical or out-of-scope claims explicitly |
| Final review | Not started for a selected paper | Review the assumption ledger, provenance links, AxiomAudit output, and reproducible build together |

The repository is therefore at the implementation stage of Phase 5, with the
Phase 6 evidence infrastructure in place. It is near a foundation release,
but it is not yet ready for a first paper release. The largest remaining work
is source-grounded transcription and review, not adding an unbounded amount of
generic Lean infrastructure.

### Release order

The recommended order is to finish the foundation release gates first, then
select one anchor paper and create a narrowly scoped paper release. For the
Haruta candidate, the release must keep the formal catalytic classification as
`undetermined` until the missing controls and turnover evidence are sourced.
An abstract-level temperature record and a preparation observation are useful
test data, but they do not stand in for the paper's conversion table,
particle-size data, spectra, or catalyst-consumption evidence.

## Expanded delivery tracks

The next work is divided into tracks so that source transcription does not get
confused with new generic Lean infrastructure.

| Track | Focus | Current position | Exit criterion |
| --- | --- | --- | --- |
| 5A | Reaction audit closure | The typed audit, core-control checks, and catalytic gate are implemented | The selected source set records catalyst identity and role, all required controls, turnover, stability, and non-consumption as sourced results or explicit `unreported` entries |
| 5B | Mechanism traceability | Haruta has a surface-only bounded mechanism, claim links, invariant proofs, and capacity bounds | The paper adapter lists phases, site assumptions, elementary steps, domains, omitted physics, and model-derived claims side by side |
| 5C | Multiphase model integration | `COPhaseAdapter` now exposes typed CO/O/CO₂ gas-surface adsorption and desorption steps on a one-site bridge | The selected adapter uses the typed phase-state and site-graph APIs for adsorption, surface reaction, and product release without losing conservation proofs |
| 6A | Characterization and spectroscopy | Typed records, calibrated axes, peak windows, processing metadata, and claim links exist | Every reported method is transcribed, or the source contains an explicit no-spectrum or no-characterization record |
| 6B | Quantitative evidence | Dimensional intervals, provenance, computational records, and fitted parameters exist | Conversion, temperature, particle-size or dispersion, conditions, and fitted values have source locators, intervals, and claim links |
| 4A | Microkinetic analysis | Rate laws, detailed balance, Euler positivity, and supplied `ODESolution` results exist | State-dependent paper laws have explicit domains, conservation invariants, positivity assumptions, and sensitivity results |
| R1 | Foundation release | The reusable library and evidence APIs build with locked dependencies | Release notes, metadata review, tag, and reproducible CI are complete |
| R2 | First paper release | Haruta remains a provisional anchor with abstract-level evidence | The source set is frozen and the paper-specific reaction audit, model, evidence, theorem, and final review gates are all complete |

The recommended order is 5A, 5B, 5C, 6A, 6B, and 4A. R1 can be tagged before
R2. Phase 7 quantum chemistry remains optional and must not block the first
paper release.

### Source acquisition order

Source work follows a fixed order. The primary paper is preferred, followed by
an explicitly cited paper, a theory source, or a computation source when the
primary paper does not contain the needed input. Every fallback keeps its
source kind and locator in the record. A missing result stays `unreported`.
The adapter must never infer a negative control, turnover, non-consumption, or
spectral assignment from the word *catalyst* alone.

## Phase 0 — Infrastructure and conventions

Deliverables

- Pinned Lean, Mathlib, and Physlib revisions
- Reproducible `lake build`
- CI that builds the library and test modules
- A convention for units, assumptions, evidence, and theorem statements
- A typed paper-claim record that distinguishes proved, assumed, reported,
  fitted, hypothetical, and out-of-scope statements
- A `#print axioms` audit for paper-facing theorems
- Separate examples and regression tests

Acceptance criteria

- A fresh checkout builds without generated files
- CI runs on every change
- Every paper-facing result identifies its nonlogical assumptions

Current status

The toolchain, locked dependencies, CI workflow, and library build are in
place. `Tests/Regression.lean` provides a dedicated regression target, and
`Tests/AxiomAudit.lean` keeps the current kernel assumptions visible for
  selected paper-facing theorems. The README and roadmap document the current
  supported scope and release gates. `Lean4catalysis/Evidence/Assumptions.lean`
  provides typed assumption entries with proposition, role, source kind,
  source locator, and description fields, together with ledger satisfaction and
  decomposition theorems. `Lean4catalysis/Evidence/PaperClaims.lean` now provides typed claim
statuses and dependent evidence records, so only a `proved` claim carries a
Lean proof of its proposition. The CO oxidation adapter now exposes a small
claim bundle in `Lean4catalysis/Catalysis/COOxidationClaims.lean` that keeps
proved conservation claims separate from a reported mechanism-domain claim.
`PaperClaim` now has an optional typed `PaperReference`; the generic adapter
leaves it empty, while the Haruta 1987 candidate adapter supplies a DOI-backed
reference. The CO adapter also exposes a `PaperCaseStudy` instance with
explicit empty references and measurements, so its incomplete review state is
visible. The Haruta candidate exposes a referenced claim set, one abstract-
level temperature record, one characterization record, and one
measurement-to-claim link. Its spectral list remains empty because the
accessible abstract does not report a spectrum.
`ClaimSet.byStatus` and its membership theorem support automated reports of
claims grouped by proof and evidence status.
`Lean4catalysis/Evidence/PaperCaseStudy.lean` now provides a container for
references, assumption ledgers, dimensional measurements, characterization
records, spectral records, and claim bundles, including a predicate for
checking that every claim has a citation.
Case-study review predicates now also expose assumption-ledger satisfaction,
assumption-source provenance, and the list of claims missing references.
Review readiness now also checks that
measurement, characterization, and spectral links point to claims in the same
case study, and that all recorded evidence has a known source kind and locator.
This source check includes paper claims and assumption entries themselves.
Measurement records can now be linked to typed claims with an explicit
supports/reports/calibrates/contradicts relation, and case studies can check
that every link points to one of their claims. `PaperCaseStudy` also records a
reported versus formal reaction nature, the proposed catalyst role, and a list
of control experiments, with queries for control kinds and results. The Haruta
candidate records catalyst-free, support-only, and substrate-only controls as
`unreported`. It is reported as catalytic, while its formal classification
remains undetermined and the initial catalytic gate does not pass. Its abstract
reports stability in a moistened gas atmosphere, but turnover and non-
consumption evidence remain `unreported`. The reaction-audit predicate now
also requires a recorded catalyst identity and role, evidence provenance,
evidence notes, and all three core controls catalyst-free, support-only, and
substrate-only before the audit is considered complete. Each control can still
be recorded as `unreported`.
The separate `reactionAuditReady` predicate isolates this first-stage review
from the later mechanism, evidence, and claim-link checks.
Paper cases now also carry mechanism records with explicit phases, site
assumptions, model domain, provenance, and notes. The Haruta adapter records
its surface-only bounded model and states the gas-phase and site-geometry
limitations directly. Review readiness now requires at least one mechanism
record, so an empty mechanism cannot pass by vacuous list checks.
Mechanism records also require claim links, making the connection from a
bounded model to a paper-facing claim explicit.
All six evidence-link families now require nonempty review notes in addition
to target and claim membership checks.
The catalytic classification gate now depends on `reactionAuditReady`, so a
negative blank result cannot pass when the surrounding audit records are
incomplete.
The CO adapter now exposes a valid forward-and-reverse surface path with
atom-invariant preservation and state restoration. It remains a bounded
reversible pair, not a claim that the paper's full catalytic cycle has been
formalized.
`COPhaseAdapter.lean` connects typed CO, O, and CO₂ species to the generic
gas-surface state. It proves total-material conservation for adsorption and
desorption, and maps the bounded surface reaction to the existing CO state
adapter with atom-invariant preservation and a one-adsorbate occupancy drop.
It also exposes typed CO diffusion over arbitrary finite site graphs with
material and capacity preservation. The one-site reaction bridge remains
explicitly provisional.
The adapter also exposes a finite surface-capacity bound. Forward reaction
preserves that bound, while reverse reaction requires an explicit capacity
precondition.
The full bounded reversible path therefore restores the initial capacity
bound as well as the atom invariant.
Its state-restoration theorem is now exposed as a proved, model-derived claim
in the Haruta candidate claim bundle, with the paper reference kept separate
from the derivation source.

## Phase 1 — Reusable chemical and physical core

Deliverables

- Element, isotope, species, charge, and phase identifiers
- Composition vectors and reaction multisets
- Physical quantities with dimensions for energy, length, mass, time,
  temperature, pressure, amount, and concentration
- Finite graphs and typed edges
- Nonnegative amounts and occupancy states
- Elemental and charge conservation
- State transitions with explicit legality conditions

Acceptance criteria

- Balanced reactions conserve elements and charge
- Illegal negative amounts cannot be produced by a legal transition
- Unit-inconsistent expressions are rejected or require an explicit
  conversion
- The API does not expose bare `ℝ` for paper-facing physical quantities

Current status

Stoichiometric vectors, reaction balance, reaction-network execution, and
several conservation theorems exist. A first dimensional quantity API is in
`Lean4catalysis/Foundations/Units.lean`, including named SI units and
same-dimension conversions. Finite typed site graphs are in
`Lean4catalysis/Foundations/Graphs.lean`. Typed phases and phase-qualified
species are in `Lean4catalysis/Foundations/ChemistryTypes.lean`. Generic
isotope records and finite molecular graphs are in
`Lean4catalysis/Foundations/MolecularStructures.lean`. Paper-specific element
labels for hydrogen, carbon, and oxygen are included there. The same module
now exposes a finite catalogue of all 118 IUPAC element symbols with atomic
numbers, bond-order values, graph valence, and a generic `ValenceBound`
predicate. Element-specific valence rules and additional molecular invariants
remain to be implemented.
The same module exposes atom and element composition projections for molecular
graphs. It now also exposes an explicit optional typical-valence convention
for H, C, and O, with unknown limits represented by `none`, plus a bridge from
generic `ValenceBound` assumptions to the element-specific predicate. Weighted
atom and isotope-element counts now have label-preservation invariance
theorems for finite molecular graphs.

## Phase 2 — Multiphase surface model

Deliverables

- Gas, liquid, bulk-solid, surface, and interface phases
- A typed site graph that supports arbitrary finite geometries
- Site types, coordination, facets, defects, and periodic identifications
- Occupancy by species with site-exclusion and multisite requirements
- Surface coverage and site-balance predicates
- Adsorption, desorption, diffusion, spillover, and vacancy transitions
- Optional lateral interactions and local environment descriptors

Acceptance criteria

- Every legal transition preserves the declared site and atom invariants
- Gas-surface and liquid-surface exchange are represented in one state
  transition framework
- The one-dimensional chain is an instance of the general graph model
- A defect cannot create an invalid occupancy through natural-number
  underflow

Current status

Hydrogen migration, gas-surface exchange, one-dimensional site
coordination, vacancy locality, and simple energy paths exist as prototypes.
`Lean4catalysis/Catalysis/Occupancy.lean` now provides a graph-independent
validated occupancy transition with capacity and total-conservation
theorems. `Lean4catalysis/Catalysis/SurfaceGraph.lean` embeds the existing
one-dimensional chain into the general graph interface. The remaining
prototypes should be refactored to use the general typed graph and occupancy
state before being used for a paper case study. A two-index site/species
occupancy and its conservation bridge are in
`Lean4catalysis/Catalysis/MultiOccupancy.lean`. Graph-based spillover paths
with legality, total conservation, and capacity preservation are in
`Lean4catalysis/Catalysis/GraphSpillover.lean`, including a multispecies path
engine. The same module now adapts multispecies spillover steps to the generic
`ElementaryStep` path engine and proves equality of both path executors.
Vacancy removal on typed
site graphs, including incident-edge locality, is in
`Lean4catalysis/Catalysis/GraphDefects.lean`. Typed gas-surface states,
capacity-aware adsorption, desorption, and total-material conservation are
in `Lean4catalysis/Catalysis/PhaseState.lean`, which also exposes graph
diffusion through the same legal species-move predicate and preserves the
global site-capacity bound. A generic elementary-step
path engine and typed adsorption/desorption steps are in
`Lean4catalysis/Catalysis/ElementarySteps.lean`, which now also includes
one-site surface exchange steps, graph diffusion steps, and arbitrary
structured invariants. The diffusion step reuses the phase-state legality
predicate and its capacity-preserving conservation theorem.
`PhaseState` now also exposes an empty-site `deactivateSite` transition that
sets the site's capacity to zero while preserving total material and the
global capacity bound.
`GraphDefects` now combines graph vacancy removal with that occupancy update
in `SurfaceDefectState`, and `ElementarySteps.vacancyStep` exposes the
combined defect event with incident-edge locality.
The legacy gas-plus-surface events in `Lean4catalysis/Catalysis/Adsorption.lean`
now also adapt to the generic elementary-step runner, with equivalent path
execution and validity theorems.
Evidence records with dimensional intervals, provenance, and evidence kinds
are in
`Lean4catalysis/Evidence/Measurements.lean`.
Interval overlap and dimensional tolerance comparisons are in
`Lean4catalysis/Evidence/Uncertainty.lean`.

A first bounded CO oxidation paper adapter is in
`Lean4catalysis/Catalysis/COOxidation.lean`, proving carbon and oxygen
conservation for `CO* + O* -> CO₂*`, a joint carbon/oxygen invariant, and
barrier-dependent Arrhenius rate properties. The adapter now also includes
the reverse surface step and its conservation proofs.
The same adapter now supplies a reversible three-species rate law and a
detailed-balance stationarity theorem. Its carbon and oxygen rate invariants
are proved independently of detailed balance.
The CO rate factor also has a dimension-aware API backed by
`DimensionalKinetics`.
`Lean4catalysis/Catalysis/COOxidationClaims.lean` packages the proved carbon,
oxygen, and joint-invariant results as typed paper claims, while keeping a
paper-reported reaction-domain statement explicitly unproved.

## Phase 3 — Elementary mechanisms and reaction pathways

Deliverables

- Elementary steps with reactant and product multisets
- Phase and site requirements for each step
- Reversible and irreversible steps
- Transition states and activation barriers
- Mechanism execution and reachability
- Catalytic-cycle predicates
- Mechanism equivalence and intermediate-necessity properties
- Path energy profiles and barrier feasibility

Acceptance criteria

- Legal mechanisms preserve elements, charge, and site balance
- A catalytic cycle restores the catalyst state while changing the desired
  product state when appropriate
- Every mechanism theorem states whether its result depends on a barrier,
  thermodynamic, or kinetic assumption
- Competing mechanisms can be represented over the same state space

Current status

Reaction-network reachability, conservation, catalytic-cycle restoration,
barriers, pathway energies, and a small three-site case study exist. The
current reaction-network layer is not yet connected to typed surface sites
or phase-aware elementary steps.

## Phase 4 — Thermodynamics and microkinetics

Deliverables

- Temperature, pressure, activity, fugacity, and standard-state data
- Chemical potentials and reaction Gibbs energies
- Adsorption equilibria and phase-equilibrium conditions
- Detailed balance and thermodynamic consistency
- State-dependent mass-action and Arrhenius rate laws
- ODE vector fields for coverages and concentrations
- Positivity, conservation invariants, steady states, and quasi-steady
  approximations
- Sensitivity and monotonicity results for barriers and parameters

Acceptance criteria

- A rate law has a declared state, parameter set, and domain
- Concentrations and coverages remain nonnegative under legal dynamics
- Conservation laws are invariants of the ODE vector field
- Equilibrium and detailed-balance results use explicit thermodynamic
  assumptions
- Arrhenius expressions require positive temperature and gas constant in
  their physical domain

Current status

Gibbs minimizer definitions, finite partition functions, simple Arrhenius
barrier lemmas, and a rate-equation prototype exist. The legacy rate equation
uses discrete step extents together with rates and remains as a compatibility
layer while state-dependent rate laws and continuous-time vector fields are
developed separately.
`Lean4catalysis/PhysicalChemistry/Microkinetics.lean` now provides a
state-dependent rate-law structure, stoichiometric vector field, and linear
conservation theorem. Reversible rate laws, detailed-balance stationarity, and positive mass-action
monomials are in `Lean4catalysis/PhysicalChemistry/DetailedBalance.lean`.
Dimension-aware Arrhenius wrappers are in
`Lean4catalysis/PhysicalChemistry/DimensionalKinetics.lean`.
`Lean4catalysis/PhysicalChemistry/RateEquations.lean` now provides an
explicit `stepRateLaw` adapter and proves that its vector field agrees with
the legacy `speciesRate`. Balanced legacy steps also produce a microkinetic
`IsConserved` weight through this adapter. The adapter deliberately ignores
the state argument. `Microkinetics.lean` now also provides a nonnegative-state
predicate, an explicit Euler adapter, and a decay-bound theorem that preserves
nonnegativity under a step-size condition. It also provides an `ODESolution`
interface for supplied differentiable trajectories and a derivative-level
conservation theorem. It also proves constancy of a conserved linear quantity
along such a supplied trajectory. ODE existence, continuous-time positivity,
and state-dependent paper laws remain follow-up work.

## Phase 5 — Paper adapters and formal case studies

The first artifact for every paper is a reaction audit. It must determine
whether the reported conversion is catalytic, stoichiometric, mixed, or still
undetermined. It must also identify the material proposed to catalyze the
reaction, its role as catalyst, cocatalyst, promoter, support, or reagent, and
the controls that distinguish catalysis from a stoichiometric reaction.

The audit records catalyst-free blank experiments and other relevant controls,
such as support-only, promoter-only, and substrate-only runs. A missing control
is recorded as `unreported`. A paper's use of the word catalyst does not by
itself set the formal reaction classification to catalytic. The formal status
can remain `undetermined` until turnover evidence and suitable controls are
available.

The initial catalytic-classification gate requires a formal catalytic status, a
catalyst role, and a negative catalyst-free control. This gate is an audit
checkpoint rather than a complete proof of a catalytic cycle. Turnover,
catalyst stability, and any stoichiometric consumption still require their own
evidence. The audit therefore records turnover, stability, and
non-consumption separately. Reported stability alone does not establish
turnover or prove that the catalyst is not consumed.

Each paper is formalized through the same sequence.

1. Complete the reaction audit and record the blank or control experiments.
2. Extract the mechanism, state variables, parameters, and paper claims.
3. Encode the physical assumptions and the source of every parameter.
4. Define the phases, surface sites, occupancy constraints, and elementary
   steps.
5. Define thermodynamic and kinetic laws with their domains.
6. Prove conservation, equilibrium, pathway, or rate claims that follow
   from the model.
7. Represent measurements, characterization records, and spectra as evidence
   records with units, provenance, processing metadata, and uncertainty.
8. Mark claims that remain hypotheses, numerical fits, or outside the
   formal model.

The first case study is provisionally the Haruta 1987 supported-gold CO
oxidation paper. A case study is complete only when the formal assumptions and
the paper's main derived claims can be read side by side.

## Suggested classic paper case studies

The following papers are candidate anchors for the first formal case studies.
They cover adsorption, non-ideal kinetics, supported metals, structure
sensitivity, spillover, and characterization or spectroscopy. The entries with
DOIs were checked against Crossref metadata. The Temkin--Pyzhev entry keeps the
printed volume and page range but is marked as a translation-sensitive record.
Haruta 1987 is the provisional project anchor. The full source set still must
be frozen before a paper formalization release.

| Candidate | Bibliographic record | Formalization target | Evidence and spectroscopy focus |
| --- | --- | --- | --- |
| Langmuir adsorption, 1916 | Irving Langmuir, “The Constitution and Fundamental Properties of Solids and Liquids. Part I. Solids,” *Journal of the American Chemical Society* **38** (1916), 2221--2295. [DOI 10.1021/ja02268a002](https://doi.org/10.1021/ja02268a002) | Monolayer adsorption, site occupancy, coverage, and the assumptions behind a Langmuir isotherm | Pressure and coverage measurements with explicit units and uncertainty |
| Langmuir plane surfaces, 1918 | Irving Langmuir, “The Adsorption of Gases on Plane Surfaces of Glass, Mica and Platinum,” *Journal of the American Chemical Society* **40** (1918), 1361--1403. [DOI 10.1021/ja02242a004](https://doi.org/10.1021/ja02242a004) | Gas--surface exchange and adsorption data linked to a finite site model | Material identity, adsorption conditions, and reported surface observations |
| Temkin--Pyzhev ammonia synthesis, 1940 | M. I. Temkin and V. Pyzhev, “Kinetics of Ammonia Synthesis on Promoted Iron Catalysts,” *Acta Physicochimica U.R.S.S.* **12** (1940), 327--356. The original Russian publication is commonly indexed as 1939, and the English translation record is used here. No DOI is assigned until a primary library record is checked. | Coverage-dependent adsorption heat, promoted-iron kinetics, and a non-ideal rate law | Ammonia rate measurements, promoter and catalyst-state records, and any reported phase or surface assignments |
| Supported metals, 1969 | Michel Boudart, “Catalysis by Supported Metals,” *Advances in Catalysis* (1969), 153--166. [DOI 10.1016/S0360-0564(08)60271-0](https://doi.org/10.1016/S0360-0564(08)60271-0) | Metal dispersion, site density, support assumptions, and structure--activity bookkeeping | Particle-size, dispersion, chemisorption, and support-characterization records when reported |
| Chemisorbed CO infrared spectroscopy, 1954 | R. P. Eischens, W. A. Pliskin, and S. A. Francis, “Infrared Spectra of Chemisorbed Carbon Monoxide,” *The Journal of Chemical Physics* **22**(10) (1954), 1786--1787. [DOI 10.1063/1.1739911](https://doi.org/10.1063/1.1739911) | Adsorbate-state records and the separation of spectral observation from peak assignment | Calibrated IR axis, peak windows, processing notes, and assignment confidence |
| Mössbauer spectroscopy, 1969 | W. Nicholas Delgass and Michel Boudart, “Application of Mössbauer Spectroscopy to the Study of Adsorption and Catalysis,” *Catalysis Reviews* **2**(1) (1969), 129--160. [DOI 10.1080/01614946908066542](https://doi.org/10.1080/01614946908066542) | Characterization evidence for catalyst phases and adsorption states | Mössbauer energy axis, line-shape or peak records, provenance, and interpretation confidence |
| Structure sensitivity, 1986 | Gabor A. Somorjai and Jose Carrazza, “Structure Sensitivity of Catalytic Reactions,” *Industrial & Engineering Chemistry Fundamentals* **25**(1) (1986), 63--69. [DOI 10.1021/i100021a009](https://doi.org/10.1021/i100021a009) | Facet or site-type assumptions, structure-sensitive rates, and model-to-paper claim links | Surface structure characterization and rate comparisons with tolerance-aware records |
| Supported gold CO oxidation, 1987 | Masatake Haruta, Tetsuhiko Kobayashi, Hiroshi Sano, and Nobumasa Yamada, “Novel Gold Catalysts for the Oxidation of Carbon Monoxide at a Temperature far Below 0 °C,” *Chemistry Letters* **16**(2) (1987), 405--408. [DOI 10.1246/cl.1987.405](https://doi.org/10.1246/cl.1987.405) | The existing bounded CO oxidation adapter, supported-metal interfaces, and particle-size or support effects | CO conversion and temperature records, catalyst preparation metadata, and only the characterization methods reported by the selected source |
| Spillover review, 1995 | W. Curtis Conner Jr. and John L. Falconer, “Spillover in Heterogeneous Catalysis,” *Chemical Reviews* **95**(3) (1995), 759--788. [DOI 10.1021/cr00035a014](https://doi.org/10.1021/cr00035a014) | Graph-based spillover transitions, support boundaries, and the distinction between mechanism evidence and hypothesis | Isotope exchange, adsorption or desorption measurements, and support characterization as reported |

The Haruta 1987 paper is the provisional anchor for the first full case study
because the repository already contains a bounded CO oxidation adapter. Its
candidate record now contains the abstract-reported temperature point, a
preparation and composition observation, and a link to the reported
reaction-domain claim. The record still has no spectrum and does not include
the full paper's particle-size or conversion table. The Eischens and
Delgass--Boudart papers are useful companion examples for testing the Phase 6
spectroscopy layer, but they are not anchor papers for the first release.

## Phase 6 — Evidence and uncertainty

Deliverables

- Measurement records and uncertainty intervals
- Characterization records for microscopy, diffraction, surface analysis,
  thermal-programmed methods, and other paper-reported observations
- Spectral observations for methods such as IR, Raman, DRIFTS, XPS, XAS,
  and related frequency-, energy-, or binding-energy-resolved data
- Calibrated axes, intensities, baseline or peak-processing metadata, and
  explicit peak-assignment confidence
- Links from characterization observations to phases, sites, species, and
  mechanism claims
- Computational evidence records for DFT and other simulations
- Parameter provenance and versioned datasets
- Tolerance-aware comparisons
- Mechanism comparison and sensitivity reports
- Explicit separation of observations, fitted parameters, and hypotheses

Acceptance criteria

- No measured or simulated number is treated as an unconditional theorem
- Every evidence record identifies whether its source is a paper, citation,
  theory, computation, or model derivation
- A numerical conclusion records its tolerance or interval
- A spectrum carries a calibrated axis, intensity units, source, and
  processing provenance
- A peak assignment or phase identification is marked as evidence, assumption,
  or hypothesis instead of being silently treated as a derived fact
- A reader can identify which paper claims are proved, assumed, or merely
  reported

Current status

`Lean4catalysis/Evidence/Characterization.lean` now provides typed
characterization methods, targets, provenance, processing notes, and
interpretation confidence. `Lean4catalysis/Evidence/Spectroscopy.lean`
provides calibrated spectral axes, typed samples, spectra, peak windows, and
spectral records that require a spectroscopic method. Full instrument models,
peak-fitting algorithms, and validated chemical assignments remain outside
this first evidence layer. `Lean4catalysis/Evidence/PaperClaims.lean` records
whether a paper-facing statement is proved, assumed, reported, fitted,
hypothetical, or outside the formal scope, while retaining source and notes.
Peak assignments now also expose an explicit sample-window predicate and a
record-level coverage predicate. Chemical peak interpretation remains an
evidence claim with confidence and basis rather than an automatic theorem.
`Lean4catalysis/Evidence/PaperCaseStudy.lean` now stores characterization and
spectral records alongside measurements. The Haruta candidate demonstrates an
abstract-level temperature record and characterization observation, and links
the latter to a reported preparation claim. Its spectral list and spectral-
link list remain empty. `Lean4catalysis/Evidence/ComputationalEvidence.lean`
now adds provenance-checked records for computational results and fitted
parameters on top of the dimensional measurement intervals. Fitted records
also retain the fitting method and software version. `PaperCaseStudy` now has
typed computational and fitted-parameter records and claim links with source
checks. The Haruta candidate keeps those lists empty until a cited computation
or fit is transcribed. Review readiness now also requires every recorded
measurement, characterization, spectrum, computation, and fitted parameter to
have a claim link, so an unlinked evidence record cannot silently pass review.
It also requires nonempty processing metadata for characterization and spectra,
requires every spectral assignment window to contain a sampled point, and
requires each recorded control experiment to retain an observation and notes.

## Optional Phase 7 — Quantum chemistry backend

Deliverables may include configuration spaces, wavefunctions, quadratic
forms, Born–Oppenheimer separation, and selected electronic-structure
approximations. The Hamiltonian layer should use explicit domains and
assumptions about unbounded operators. This phase strengthens the source of
energy inputs but is not required for the first catalytic paper studies.

## Repository structure

```text
Lean4catalysis/
├── Tests.lean
├── Tests/
│   ├── Regression.lean
│   └── AxiomAudit.lean
├── Foundations/
│   ├── Units.lean
│   ├── ChemistryTypes.lean
│   ├── MolecularStructures.lean
│   ├── Species.lean
│   ├── Graphs.lean
│   ├── Stoichiometry.lean
│   └── ReactionNetworks.lean
├── PhysicalChemistry/
│   ├── Thermodynamics.lean
│   ├── Kinetics.lean
│   ├── RateEquations.lean
│   ├── Microkinetics.lean
│   ├── DetailedBalance.lean
│   ├── DimensionalKinetics.lean
│   ├── StatisticalMechanics.lean
│   └── ThermodynamicPotentials.lean
├── Catalysis/
│   ├── Phases.lean
│   ├── SiteGraphs.lean
│   ├── Occupancy.lean
│   ├── MultiOccupancy.lean
│   ├── GraphSpillover.lean
│   ├── GraphDefects.lean
│   ├── SurfaceGraph.lean
│   ├── PhaseState.lean
│   ├── ElementarySteps.lean
│   ├── COOxidation.lean
│   ├── COOxidationClaims.lean
│   ├── Mechanisms.lean
│   ├── Pathways.lean
│   └── CaseStudies/
├── Evidence/
│   ├── Assumptions.lean
│   ├── Characterization.lean
│   ├── Measurements.lean
│   ├── PaperCaseStudy.lean
│   ├── PaperClaims.lean
│   ├── Spectroscopy.lean
│   ├── Uncertainty.lean
│   └── ComputationalEvidence.lean
└── QuantumChemistry/
    ├── Configuration.lean
    ├── Wavefunction.lean
    └── Hamiltonian.lean
```

The current package name is `lean4catalysis`, with the Lean root namespace
`Lean4Catalysis`. The package name, module imports, and directory conventions
should stay consistent across the repository.

## Definition of done for the first paper

The first paper formalization is complete when:

- The mechanism and all relevant phases are represented
- Physical quantities have units and declared domains
- Legal transitions preserve the required invariants
- The main mathematical conclusions compile as theorems
- Numerical and experimental inputs are separated from theorems
- `#print axioms` and the assumption ledger are reviewed
- The formal model documents which paper claims are outside its scope

## Immediate next steps

1. Freeze the Haruta source set and write down which full-paper inputs are
   accessible, which come from citations, and which remain unavailable.
2. Complete the reaction audit from that source set without changing the
   formal classification until the required controls and turnover evidence are
   sourced.
3. Connect the bounded CO adapter to the typed gas-surface and graph-site
   transitions, keeping the surface-only limitations explicit.
4. Transcribe the paper's measured conditions, characterization methods, and
   spectra, or add explicit no-spectrum and no-characterization records.
5. Add source-located conversion, particle-size or dispersion, and rate data
   as dimensional intervals, then link them to paper claims.
6. Prove the selected model's conservation, path, capacity, equilibrium, and
   rate conclusions under an assumption ledger, and review `#print axioms`.
7. Close the foundation release gates before creating the first paper tag.
