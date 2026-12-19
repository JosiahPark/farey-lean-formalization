# Farey discrepancy and sparse sampling

Josiah Park, [*Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero boundary*](https://github.com/JosiahPark/Farey-Sequences-and-RH/blob/main/Farey_Discrepancy_Mean_Sq.pdf) ([16 December 2026 revision](https://github.com/JosiahPark/Farey-Sequences-and-RH/blob/1bb57298afb65a35bb5fc8511b81666aa43b6c59431a10c8eab7ddfbf36987ae/Farey_Discrepancy_Mean_Sq.tex)).

## Lean verification status

[![Verify Farey on main](https://github.com/JosiahPark/farey-lean-formalization/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/JosiahPark/farey-lean-formalization/actions/workflows/verify.yml?query=branch%3Amain)
**[Interactive roadmap](https://josiahpark.github.io/farey-lean-formalization/)** · [Paper results](ROADMAP.md#paper-results) · [Axiom audit](verification/STATUS.md)

**19 December 2026 review.** The [16 December Lean run](https://github.com/JosiahPark/farey-lean-formalization/actions/runs/49917549161) at [`b3d836d2b6`](https://github.com/JosiahPark/farey-lean-formalization/commit/b3d836d2b605e3156db4027cbad869cb4c6773d15b228e1de5fbafa582ff57d2) audited **43 public theorems** across six modules. They support **10 of 30 work items** (A1–A6, B1, D1, D2 and D5). Of 17 paper results, **one** has all its mapped items verified, three have partial support and 13 remain open.

| Result | What Lean establishes | What remains |
| --- | --- | --- |
| [Equation 1.1](https://josiahpark.github.io/farey-lean-formalization/#P11) | The diagonal plan attains the minimum squared cost over split Borel plans. | All listed steps are complete. The identification with the paper’s joint measures is outside the Lean proof. |
| [Lemma 2.1](https://josiahpark.github.io/farey-lean-formalization/#L21) | B1 gives the Ramanujan sum for ordered rational nodes and their one-based real indexing. | [B2 · Parseval](https://josiahpark.github.io/farey-lean-formalization/#B2) is next, followed by B3 on divisor squares. |
| [Equation 1.2](https://josiahpark.github.io/farey-lean-formalization/#P12) | A6 supplies the optimal transport cost. | B2 and the Sobolev equality case in B6. |
| [Corollary 4.3](https://josiahpark.github.io/farey-lean-formalization/#C43) | D1, D2 and D5 give the abstract one-sided bound criterion. | [Theorem 4.2](https://josiahpark.github.io/farey-lean-formalization/#T42) (D4) and the deduction using zero symmetry (D6). |

**The exact sampled exponent and the equivalence with RH remain unproved in Lean.** The [generated checklist](ROADMAP.md) lists the currently ready items and the outstanding steps for every result.

[![Verification progress by paper section. Select the image for the ordered checklist.](docs/roadmap.svg)](ROADMAP.md)

**[Dependency graph](https://josiahpark.github.io/farey-lean-formalization/?view=graph#D4)** · [Full SVG](docs/dependencies.svg) · [Work items](https://josiahpark.github.io/farey-lean-formalization/explorer.html) · [Ordered proof checklist](ROADMAP.md) · [Theorems and axioms](verification/STATUS.md) · [Verification runs](https://github.com/JosiahPark/farey-lean-formalization/actions/workflows/verify.yml)

Solid lines connect prerequisites and dashed lines connect work items to paper results. The dependency graph traces prerequisites in teal and consequences in purple. Green indicates a verified work item, amber means all listed prerequisites are verified, and white means at least one is missing. The counts describe coverage of the roadmap. The remaining items vary in difficulty.

## Scope of the proofs

A5 in [Nodes.lean](Farey/Nodes.lean) orders the positive reduced Farey nodes without duplicates and proves the two sums used in A4. Reflection sends q to 1 − q on the closed set of nodes. Removing zero preserves the sum.

A6 in [Transport.lean](Farey/Transport.lean) proves that the diagonal plan attains the minimum in (1.1). A plan consists of Borel measures indexed by source cell and target node. Only the restrictions to the source cells are used. Testing against all sums uᵢ(t) + vⱼ fixes the uniform source and equal target masses. The proof integrates each cell, applies reflection, and uses a dual price at each target to bound every competing plan. The paper states the minimization over joint measures.

B1 in [Quadratic.lean](Farey/Quadratic.lean) first proves a finite grid decomposition for arbitrary complex functions on rational nodes. Möbius cancellation assigns each reduced node total weight one. Applying the decomposition to the positive exponential gives the divisor sum in Lemma 2.1 for every positive integer frequency, both for `orderedNodes` and for the one-based real nodes `node n k`. The regression suite checks the grid weights exactly and compares frequencies 1–100 numerically at each order.

D5 in [Subpower.lean](Farey/Subpower.lean) assumes X(n) > 1 and X(n) → ∞. The negative-part exponent tends to zero exactly when every ε > 0 admits a constant C ≥ 0 with J(n) ≥ −C X(n)^ε for all n ≥ 1. The real-valued limsup formulation includes eventual upper boundedness. Applying this criterion to the paper’s sampled expression still requires the analytic reconstruction and exact exponent theorem.

The [exact arithmetic tests](verification/check.py) compare all three expressions in (2.1) and the squared transport formula for orders 1–100. They use positive Farey nodes, including 1 and omitting 0. The tests also compare adjusted costs at both ends of each cell against all targets through order 15, then against neighboring and extreme targets through order 100. Finite tests cannot establish a general theorem.

The paper's conditional estimates require explicit inputs. Keep RH, Dirichlet GRH, simplicity and the negative-moment assumption (7.6) separate. The interactive map adapts the [Stealth roadmap](https://github.com/JosiahPark/stealth-non-lattice/blob/main/stealth-lean/docs/roadmap.html).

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

Declare each public theorem at column one in namespace `Farey` in `Farey/*.lean` and import the module in `Farey.lean`. The audit allows only propext, Classical.choice and Quot.sound. Edit [the roadmap data](docs/roadmap_config.json) and [roadmap template](tools/stealth.html), [result mappings](tools/results.json) and [explorer template](tools/template.html) instead of generated pages. Run `python3 tools/build_roadmap.py` to preview using the last audit.

Manuscript SHA-256 at project initialization is `bcbdad7fd59c3a7352ccf4d40d3fd15d976fd0a200102503a7477cb25f69df2a`.
