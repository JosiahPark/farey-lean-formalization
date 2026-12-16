# Farey discrepancy | Lean verification

Formalization project for Josiah Park’s [Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero boundary](https://github.com/JosiahPark/Farey-Sequences-and-RH/blob/main/Farey_Discrepancy_Mean_Sq.pdf), 14 December 2026.

**Status** · [Six Lean lemmas compiled and passed the axiom audit](https://github.com/JosiahPark/farey-lean-formalization/actions/runs/49863562563) at dba1f63. Exact rational tests passed at orders 1–100. The sampled criterion and analytic theorems remain open in this project. No proof of RH is claimed.

[Explore the roadmap](docs/index.html) by downloading the HTML and opening it locally. The graph below shows the main dependencies.

```mermaid
flowchart TD
  A["2.1 • Quadratic form"] --> B["§2 • Mellin transform"]
  B --> C["3.1 • Reconstruction"]
  C --> D["4.2 • Sampled exponent"]
  Q["4.1 • Holomorphic quadrature"] --> D
  P["2.2 • Positivity"] --> D
  D --> E["4.3 • RH criterion"]
  A --> F["7.1 • Weak Mertens equivalence"]
  A --> G["7.3 • Density asymptotic"]
  H["RH, simplicity and (7.6)"] --> G
  G --> I["7.4 • Applications"]
```

## Verification scope

| Source | Implementation | Remaining work |
|---|---|---|
| §1 | [Rank error, transport cell and cancellation](Farey/Discrepancy.lean) | Construct the positive Farey nodes, prove their reflection sum, integrate and sum the cells |
| Lemma 2.1 | [Exact tests](verification/check.py) compare direct discrepancy, the gcd form and weighted divisor squares | Prove the identities for all orders |
| Corollary 4.3 | [Negative part and finite prefix](Farey/Sampling.lean) | Connect the limsup to the bound and formalize the zero symmetry argument |
| §§5–7 | No formal claims | Track RH, Dirichlet GRH, simplicity and negative moments as separate hypotheses where required |

Use the PDF with SHA-256 `bcbdad7fd59c3a7352ccf4d40d3fd15d976fd0a200102503a7477cb25f69df2a`. The article link follows main. Compare hashes before updating theorem references.

## Reproduce

Run from the repository root with Python 3.10+ and Elan.

```sh
python3 verification/check.py
lake update
lake exe cache get
lake build
bash verification/audit.sh
```

Lean and Mathlib target v4.35.0. Commit the Lake manifest after the first successful dependency resolution. CI runs on pushes, pull requests and manual dispatch. Keep named theorems at column one in namespace Farey in Farey/*.lean so the audit discovers them. It checks printed dependencies against propext, Classical.choice and Quot.sound. A green build covers only the imported declarations. Finite tests cannot establish an asymptotic or the Riemann hypothesis.
