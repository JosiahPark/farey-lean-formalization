# Farey discrepancy and sparse sampling

Josiah Park, [*Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero boundary*](https://github.com/JosiahPark/Farey-Sequences-and-RH/blob/main/Farey_Discrepancy_Mean_Sq.pdf) (14 December 2026).

## Lean verification roadmap

**[Explore the proof](https://josiahpark.github.io/farey-lean-formalization/)** · [Theorem 4.2](https://josiahpark.github.io/farey-lean-formalization/#T42) · [Corollary 4.3](https://josiahpark.github.io/farey-lean-formalization/#C43)

The main view adapts the [Stealth roadmap HTML](https://github.com/JosiahPark/stealth-non-lattice/blob/main/stealth-lean/docs/roadmap.html). Six section bands connect the work items to 17 results. Solid lines represent prerequisites and dashed lines point to the paper results. Select a result to inspect its supporting items. An in-progress result still has unverified steps.


[![Verification progress by paper section. Select the image for the ordered checklist.](docs/roadmap.svg)](ROADMAP.md)

**[Dependency graph](https://josiahpark.github.io/farey-lean-formalization/?view=graph#D4)** · [Full SVG](docs/dependencies.svg) · [Work items](https://josiahpark.github.io/farey-lean-formalization/explorer.html) · [Ordered proof checklist](ROADMAP.md) · [Theorems and axioms](verification/STATUS.md) · [Verification runs](https://github.com/JosiahPark/farey-lean-formalization/actions/workflows/verify.yml)

The graph traces upstream prerequisites in teal and downstream consequences in purple. Arrows describe manuscript and formalization dependencies. They do not certify Lean proofs.

Open the interactive map in your browser and filter by Ready, Verified or Waiting. Select a card to inspect its statement, source, prerequisites and dependent results. Green marks an audited lemma, amber marks work with no outstanding prerequisites on this map, and white marks work that depends on other items.

## Scope

The first [passing build](https://github.com/JosiahPark/farey-lean-formalization/actions/runs/49863562563) verified six supporting lemmas. These include the rank identity, cell algebra, cancellation under two sum hypotheses, and reductions for one-sided bounds. The full quadratic identity, analytic reconstruction, sampled exponent and RH equivalence remain open in this formalization. A count of work items does not measure the fraction of mathematical difficulty resolved.

The [exact arithmetic tests](verification/check.py) compare all three expressions in (2.1) and the squared transport formula for orders 1–100. They use positive Farey nodes, including 1 and omitting 0. Finite tests cannot establish a general theorem.

The paper's conditional estimates require explicit inputs. Keep RH, Dirichlet GRH, simplicity and the negative-moment assumption (7.6) separate. The roadmap uses the [stealth-non-lattice](https://github.com/JosiahPark/stealth-non-lattice) project as a model.

## Build and audit

Use Graphviz (dot), Python 3.10+ and Elan from this directory. Lean and Mathlib target v4.35.0.

```sh
python3 verification/check.py
lake update
lake exe cache get
lake build
bash verification/audit.sh
```

CI runs on pushes, pull requests and manual dispatch. After a passing main build it refreshes the checklist, diagram, interactive page and [machine-readable report](verification/STATUS.json) if their contents changed.

Declare each named theorem at column one in namespace Farey in Farey/*.lean and import the module in Farey.lean. The audit allows only propext, Classical.choice and Quot.sound. Edit [the roadmap data](docs/roadmap_config.json) and [roadmap template](tools/stealth.html), [result mappings](tools/results.json) and [explorer template](tools/template.html) instead of generated pages. Run `python3 tools/build_roadmap.py` to preview using the last audit.

Manuscript SHA-256 at project initialization is `bcbdad7fd59c3a7352ccf4d40d3fd15d976fd0a200102503a7477cb25f69df2a`.
