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

The first [passing build](https://github.com/JosiahPark/farey-lean-formalization/actions/runs/49863562563) verified six supporting lemmas. The December 16 update adds two complete roadmap items. A5 constructs the positive reduced Farey nodes of order n, orders them without duplicates, and proves both sum hypotheses of A4 through reflection q ↦ 1 − q and the arithmetic series. D5 proves that the nonnegative negative-part exponent tends to zero exactly when every ε > 0 admits a constant C ≥ 0 with J(n) ≥ −C X(n)^ε for all n ≥ 1, assuming X(n) > 1 and X(n) → ∞. The real-valued limsup form is proved with eventual upper boundedness, since Lean's real limsup assigns a default value to unbounded sequences.

A6 in [Transport.lean](Farey/Transport.lean) proves that the diagonal plan attains the minimum in (1.1). A plan consists of Borel measures indexed by source cell and target node. Only the restrictions to the source cells are used. Testing against all sums uᵢ(t) + vⱼ fixes the uniform source and equal target masses. The proof integrates each cell, applies reflection, and uses a dual price at each target to bound every competing plan. The identification with the usual joint-measure notation is explained in the paper.

B1 in [Quadratic.lean](Farey/Quadratic.lean) first proves a finite grid decomposition for arbitrary complex functions on rational nodes. Möbius cancellation assigns each reduced node total weight one. Applying the decomposition to the positive exponential gives the divisor sum in Lemma 2.1 for every positive integer frequency, both for `orderedNodes` and for the one-based real nodes `node n k`. The regression suite checks the grid weights exactly and compares frequencies 1–100 numerically at each order.

The full quadratic identity, analytic reconstruction, sampled exponent and RH equivalence remain open in this formalization. A count of work items does not measure the fraction of mathematical difficulty resolved.

The [exact arithmetic tests](verification/check.py) compare all three expressions in (2.1) and the squared transport formula for orders 1–100. They use positive Farey nodes, including 1 and omitting 0. The tests also compare adjusted costs at both ends of each cell against all targets through order 15, then against neighboring and extreme targets through order 100. Finite tests cannot establish a general theorem.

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

Modules use targeted Mathlib imports to reduce build time. Declare each named theorem at column one in namespace Farey in Farey/*.lean and import the module in Farey.lean. The audit allows only propext, Classical.choice and Quot.sound. Edit [the roadmap data](docs/roadmap_config.json) and [roadmap template](tools/stealth.html), [result mappings](tools/results.json) and [explorer template](tools/template.html) instead of generated pages. Run `python3 tools/build_roadmap.py` to preview using the last audit.

Manuscript SHA-256 at project initialization is `bcbdad7fd59c3a7352ccf4d40d3fd15d976fd0a200102503a7477cb25f69df2a`.
