# Changelog

All notable changes will be recorded here. The project has not made a tagged
release yet.

## Unreleased

- Added an explicit release plan that separates the reusable foundation
  release from the first paper formalization release.
- Replaced the repository template README with project setup, scope, evidence
  discipline, module layout, and known limitations.
- Added provenance-aware characterization, spectroscopy, computational, and
  fitted-parameter records with claim-link checks.
- Added reaction-audit records for catalyst identity, catalyst role, control
  experiments, turnover, stability, and non-consumption evidence.
- Made a complete reaction audit require recorded catalyst-free, support-only,
  and substrate-only controls while preserving `unreported` results.
- Added a standalone `reactionAuditReady` predicate for the first paper-review
  stage before mechanism and evidence checks.
- Added mechanism records with explicit phases, site assumptions, model
  domains, and provenance for paper adapters.
- Required review-ready paper cases to contain at least one mechanism record.
- Added claim links for mechanism records and required those links in review
  readiness.
- Added a valid forward-and-reverse bounded CO surface path with invariant and
  state-restoration theorems.
- Added finite surface-capacity bounds for forward and reverse CO surface
  transitions.
- Proved capacity preservation for the complete bounded reversible path.
- Added the bounded mechanism state-restoration result to the paper claim
  bundle as a proved model-derived claim.
- Required nonempty review notes on every evidence-link family.
- Made the catalytic classification gate require a complete reaction audit
  before evaluating turnover and non-consumption evidence.
- Added a typed one-site CO/O/CO₂ gas-surface adapter with adsorption and
  desorption conservation theorems.
- Added a bounded typed surface oxidation bridge to the CO state adapter with
  atom-invariant and occupancy-drop theorems.
- Added typed CO graph-diffusion entry points with material and capacity
  preservation theorems.
- Added the Apache-2.0 license, package author metadata, and project-wide
  copyright headers with the header-style linter enabled.
- Made case-study review readiness require claim links for every recorded
  measurement, characterization, spectrum, computation, and fitted parameter.
- Added source-kind provenance to assumption entries and made review readiness
  reject assumptions without a known source locator.
- Added spectroscopy and characterization completeness gates for processing
  metadata and sampled peak-assignment windows.
- Added control-experiment completeness checks for observations and audit
  notes.
- Kept the Haruta 1987 case study as a candidate with abstract-level evidence
  only. Missing source data remain explicitly unreported or empty.

## Planned foundation release

The first tagged foundation release will include the pinned Lean and
dependency revisions, the tested reusable library, the evidence layer, and a
release note that lists the supported scope and known limitations. The package
uses Apache-2.0 and records `yhong-ut` as its author metadata. A final
maintainer review is required before that tag is created.
