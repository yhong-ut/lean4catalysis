# Roadmap: Building LeanChem — a formal chemistry library in Lean 4

> Approach this as a small mathematical research project rather than a
> software project that tries to reproduce a chemistry textbook.

Long-term objective:

**Build a machine-checkable mathematical foundation for chemistry,
from molecular quantum mechanics to catalysis and reaction mechanisms.**

Use Physlib and Mathlib as foundations, but develop LeanChem as an
independent library with its own definitions, abstractions and theorems.

One architectural principle from day one:

> Separate mathematical definitions, physical assumptions,
> experimental evidence and derived theorems.

For example, conservation of atoms can be proved mathematically from a
reaction representation. Whether a particular catalyst actually follows
a proposed mechanism requires experimental evidence.

## 1. Overall architecture

**Application layer: Catalysis**

Hydrogen spillover · Active sites · Surface reactions · Mechanisms

**Reaction chemistry**

Stoichiometry · Kinetics · Reaction networks

**Materials chemistry**

Surfaces · Adsorption · Diffusion

**Quantum chemistry**

Molecular Hamiltonians · Wavefunctions · Electronic structure

**Physical chemistry**

Thermodynamics · Statistical mechanics · Kinetics

**Mathematical foundations**

Real analysis · Linear algebra · Functional analysis ·
Probability · Graph theory

**Infrastructure**

Lean 4 · Mathlib · Physlib · Lake · Testing

The architecture is modular: the reaction network library does not
depend on quantum mechanics, for example. Both are usable independently.

## 2. Development phases

Each phase produces a usable library, not just unfinished definitions.

### Phase 0 — Infrastructure and compatibility

Goal: reproducible development environment.

| Task    | Deliverable            |
| ------- | ---------------------- |
| Lean 4  | Pinned toolchain       |
| Mathlib | Working dependency     |
| Physlib | Compatible dependency  |
| Lake    | Reproducible builds    |
| Git     | Versioned source       |
| CI      | Automatic build + test |

Decisions:

- Pin exact Lean and dependency revisions.
- Keep Physlib behind a small interface.
- Do not modify Mathlib or Physlib directly.
- A fresh clone must build.

**Acceptance criterion:** `lake build` succeeds from a clean checkout.

Status: done — `lake build` passes on Lean 4.37.1.

### Phase 1 — Mathematical chemistry foundations

First major milestone. A mathematical language for chemistry before
formalizing individual chemical theories.

| Module       | Mathematical objects               |
| ------------ | ---------------------------------- |
| Units        | Dimensions and physical quantities |
| Elements     | Atomic numbers, element identities |
| Isotopes     | Proton and neutron counts          |
| Species      | Molecular composition and charge   |
| Molecules    | Atoms, bonds, molecular structure  |
| Geometry     | Atomic coordinates and distances   |
| Reactions    | Stoichiometric vectors             |
| Conservation | Elemental and charge conservation  |

Represent a species by elemental counts. For water with dimensions
(H, O):

```text
c_H2O = [2, 1]
```

A reaction is represented by `S ν = 0`, where `S` is the elemental
composition matrix and `ν` is the stoichiometric vector.

First theorem: **every correctly balanced reaction conserves each
element.** Prove it in Lean, do not axiomatize it.

Other theorems:

1. Atom conservation.
2. Charge conservation.
3. Stoichiometric equivalence.
4. Reaction composition under concatenation.
5. Conservation under reaction-network execution.

This layer does not require Physlib.

### Phase 2 — Physical chemistry

Four independent modules.

**2A. Thermodynamics**

```text
dU = T dS − P dV + Σ μᵢ dnᵢ
```

Internal energy, entropy, temperature, pressure, chemical potential,
Gibbs free energy, equilibrium conditions. Theorems: Gibbs minimization,
chemical potential vs. equilibrium, spontaneity conditions.

**2B. Chemical kinetics**

```text
dCᵢ/dt = Σⱼ νᵢⱼ rⱼ
```

Rates, rate laws, ODEs, reaction order, Arrhenius equation,
steady-state approximations.

**2C. Statistical mechanics**

```text
Z = Σᵢ e^(−β Eᵢ)
```

Partition functions, Boltzmann distributions, ensemble averages,
free energy, micro-to-macro connections.

**2D. Quantum mechanics**

Hilbert spaces, observables, self-adjoint operators, eigenstates,
time evolution, expectation values. Physlib is especially useful here.

### Phase 3 — Molecular quantum chemistry

Major research milestone. Current focus of `MolecularHamiltonian.lean`.

```text
QuantumChemistry/
├── Configuration.lean
├── Wavefunction.lean
├── Hamiltonian.lean
├── CoulombPotential.lean
├── KineticEnergy.lean
├── BornOppenheimer.lean
├── HartreeFock.lean
├── DensityFunctional.lean
└── MolecularOrbitals.lean
```

Order: configuration → wavefunctions (with fermionic antisymmetry) →
Hamiltonian (kinetic + Coulomb + domains) → Born–Oppenheimer →
Hartree–Fock / DFT as approximation frameworks.

Do not prove all of DFT at first. Formalize definitions and explicit
assumptions. For the Hamiltonian, use quadratic forms and
operator-domain theory rather than assuming unbounded operators are
automatically well-defined and self-adjoint.

### Phase 4 — Surface chemistry and heterogeneous catalysis

Target application.

```text
Catalysis/
├── Surface/
│   ├── CrystalStructure.lean
│   ├── SurfaceSites.lean
│   ├── Defects.lean
│   └── Adsorption.lean
├── Migration/
│   ├── Diffusion.lean
│   ├── HydrogenMigration.lean
│   └── Spillover.lean
├── Reactions/
│   ├── ElementarySteps.lean
│   ├── ReactionPathways.lean
│   └── EnergyBarriers.lean
└── Mechanisms/
    ├── Mechanism.lean
    └── MechanismVerification.lean
```

| Concept           | Representation                                |
| ----------------- | --------------------------------------------- |
| Active site       | Node in a surface structure                   |
| Adsorption        | State transition                              |
| Desorption        | Reverse transition                            |
| Diffusion         | Transition between sites                      |
| Migration barrier | Energy / transition-state barrier             |
| Surface coverage  | Occupancy function                            |
| Spillover         | Transfer between site populations             |
| Reaction pathway  | Sequence of elementary transitions            |

Catalyst as a site network `G = (V, E)` with occupancy `h : V → ℕ`.
Migration moves one H from `u` to `v`:

```text
h'(u) = h(u) − 1, h'(v) = h(v) + 1
```

Theorem: **hydrogen conservation under spillover,**
`Σ h' = Σ h`. Machine-checkable; thermodynamic favorability builds on it.

### Phase 5 — Formal reaction mechanisms

Prove properties of mechanisms: reachability, necessity of
intermediates, atom-conservation violations, mechanism equivalence,
catalytic cycles returning to the original state, energy-profile
feasibility. Direction: mechanistic identifiability — can two mechanisms
give the same macroscopic kinetics?

### Phase 6 — Experimental evidence and scientific verification

Separate layer, not mixed into physical definitions.

```text
Evidence/
├── Measurement.lean
├── Uncertainty.lean
├── Spectroscopy.lean
├── KineticData.lean
├── ComputationalEvidence.lean
└── MechanismEvidence.lean
```

Distinguish: proven theorem vs. assumption-derived result vs. measured
observation vs. simulation vs. hypothesis. This makes LeanChem useful
for scientific auditing.

## 3. Repository structure

```text
LeanChem/
├── lakefile.toml
├── lean-toolchain
├── README.md
├── LICENSE
├── LeanChem.lean
├── LeanChem/
│   ├── Foundations/
│   ├── PhysicalChemistry/
│   │   ├── Thermodynamics/
│   │   ├── Kinetics/
│   │   └── StatisticalMechanics/
│   ├── QuantumChemistry/
│   │   ├── Configuration.lean
│   │   ├── Wavefunction.lean
│   │   └── Hamiltonian.lean
│   ├── Materials/
│   ├── Catalysis/
│   ├── ReactionNetworks/
│   └── Evidence/
├── LeanChemTest/
│   ├── Stoichiometry.lean
│   ├── Hamiltonian.lean
│   └── Spillover.lean
└── docs/
    ├── Architecture.md
    ├── Conventions.md
    └── ScientificAssumptions.md
```

Current package name is `Lean4chemistry`; the `LeanChem` tree above is
the target layout. New modules go under `Lean4chemistry/` with the same
subdivision.

## 4. Development schedule

Part-time milestones, not guarantees. Quantum Hamiltonian theory in
particular may take longer than the other phases.

1. Week 1: environment + foundations (units, elements, composition,
   first conservation theorem). First working release.
2. Weeks 2–3: reaction mathematics (stoichiometric matrices, networks,
   elemental + charge conservation).
3. Weeks 4–6: physical chemistry (thermo, kinetics, equilibrium,
   energy landscapes).
4. Weeks 7–10: quantum chemistry (configuration, wavefunctions,
   Hamiltonian, operators, Born–Oppenheimer).
5. Weeks 11–14: catalysis (sites, adsorption/desorption, migration,
   spillover).
6. Afterwards: mechanisms, evidence, competing-mechanism comparison.

## 5. Design decisions

1. **No unnecessary axioms.** Prove consequences; label physical /
   empirical assumptions explicitly.
2. **Dimensional correctness.** Do not use bare `ℝ` for everything;
   keep energy, length, mass distinct.
3. **Avoid circular definitions.** Define stoichiometry independently,
   then prove conservation.
4. **Separate computational from mathematical chemistry.** Numerical
   DFT and exact statements both belong here but must not be confused.
5. **Audit every theorem.** Use `#print axioms` to track assumptions.

## 6. What to build first

Three small proof-of-concepts, implemented sequentially:

- **Project A: chemical stoichiometry.** Species as element-count
  vectors, reactions as stoichiometric vectors, `S ν = 0`, atom and
  charge conservation. No Physlib. Done in
  `Lean4chemistry/Foundations/Stoichiometry.lean`; extended with
  network execution (`ReactionNetworks.lean`: concatenation,
  per-species net change, catalytic-cycle restoration) and mechanism
  reachability (`Mechanism.lean`: reflexive/transitive reachability,
  conservation, `decide`-checked futile cycle).
- **Project B: molecular Hamiltonian.** Potential part done in
  `Lean4chemistry/MolecularHamiltonian.lean` (coalescence-free domain,
  nonnegativity, Born–Oppenheimer split, hydrogen reduction to
  Physlib); classical kinetic data done (`kineticN`/`kineticE`,
  nonnegativity, rest-is-zero, total-energy BO shape); operator domains
  are recorded in `Lean4chemistry/OperatorDomains.lean`.
- **Project C: hydrogen spillover.** Single-migration and whole-path
  conservation done in `Lean4chemistry/Catalysis/Spillover.lean`
  (`ValidPath` threads per-step legality); gas–surface exchange done
  in `Lean4chemistry/Catalysis/Adsorption.lean` (adsorb/desorb/hop
  events with `ValidAds` path conservation); barriers and feasibility
  done in `Lean4chemistry/Catalysis/Barriers.lean` (step/path barrier,
  feasible-budget bound, downhill-zero); thermodynamics starter done
  in `Lean4chemistry/PhysicalChemistry/Thermodynamics.lean`
  (equilibrium-as-minimizer, spontaneity, Gibbs state-function over
  networks); kinetics done in
  `Lean4chemistry/PhysicalChemistry/Kinetics.lean` (Arrhenius rate,
  barrier monotonicity, downhill-at-prefactor via the barrier layer);
  rate equations done in
  `Lean4chemistry/PhysicalChemistry/RateEquations.lean`
  (`dC/dt = Σνr`, stationarity at zero rates, element conservation);
  statistical mechanics done in
  `Lean4chemistry/PhysicalChemistry/StatisticalMechanics.lean`
  (partition positivity, Boltzmann weights sum to one, ensemble
  averages, `Z = exp(−βF)`); surface-crystal sites done in
  `Lean4chemistry/Catalysis/SurfaceSites.lean` (1D periodicity,
  coordination bounds, endpoint/interior counts, surface predicate);
  vacancy defects done in `Lean4chemistry/Catalysis/Defects.lean`
  (neighbor loss, far sites untouched, locality); pathway energetics
  done in `Lean4chemistry/Catalysis/PathwayEnergy.lean` (site-energy
  landscape, single-hop cost is max(0, Δsite energy), feasible paths
  fit budgets). Operator domains are recorded in
  `Lean4chemistry/OperatorDomains.lean` (coalescence-free Coulomb domain,
  supplied kinetic regularity domain, and their Hamiltonian intersection).
  A three-site reaction-pathway case study is recorded in
  `Lean4chemistry/Catalysis/CaseStudies.lean`.
  Thermodynamic potentials are extended in
  `Lean4chemistry/PhysicalChemistry/ThermodynamicPotentials.lean` with
  Gibbs entropy and pressure-volume monotonicity lemmas.
