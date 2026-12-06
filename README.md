# Order-Two Morita Classes Without Connected Anti-Automorphic Representatives in Braided Fusion Categories

[![CI](https://github.com/shubhamphal/mathoverflow-382559/actions/workflows/ci.yml/badge.svg)](https://github.com/shubhamphal/mathoverflow-382559/actions/workflows/ci.yml)
[![Palomar Preflight](https://github.com/shubhamphal/mathoverflow-382559/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/shubhamphal/mathoverflow-382559/actions/workflows/palomar-preflight.yml)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

This repository contains a complete, self-contained Lean 4 formalization and companion AMS LaTeX
paper ([`paper/mathoverflow_382559.tex`](paper/mathoverflow_382559.tex),
[`paper/mathoverflow_382559.pdf`](paper/mathoverflow_382559.pdf)) resolving in the affirmative
[MathOverflow question 382559](https://mathoverflow.net/questions/382559) (*"Can a braided fusion
category have an order-2 Morita equivalence class which cannot be simultaneously connected and
isomorphic to its opposite?"*, posed by Theo Johnson-Freyd on January 29, 2021 and revised on
January 30, 2021, with clarifying comments by Noah Snyder and Theo Johnson-Freyd).

## Mathematical Summary

For a braided fusion category $\mathcal{B}$ over $\mathbb{C}$ with braiding $c$, two unital
associative algebra objects $A, C \in \mathrm{Alg}(\mathcal{B})$ are Morita equivalent
($A \sim_{\mathrm{M}} C$) if their right module categories $\mathrm{Mod}_{\mathcal{B}}(A)$ and
$\mathrm{Mod}_{\mathcal{B}}(C)$ are equivalent as $\mathbb{C}$-linear left $\mathcal{B}$-module
categories. An algebra object $A$ is connected if
$\mu(A) = \dim_{\mathbb{C}} \mathrm{Hom}_{\mathcal{B}}(\mathbf{1}, A) = 1$, and carries braided and
reverse-braided opposites $A^{\mathrm{op}} = (A, m_A \circ c_{A, A}, u_A)$ and
$A^{\mathrm{rev\text{-}op}} = (A, m_A \circ c_{A, A}^{-1}, u_A)$. We prove:

1. **Symmetric and modular affirmative resolutions (Theorem 1.1):** Let
   $K_{32} = (\mathbb{Z}/4\mathbb{Z})^2 \times (\mathbb{Z}/2\mathbb{Z})$ be the order-$32$ central
   quotient of $\mathrm{Heis}(\mathbb{Z}/4\mathbb{Z})$ with normalized sign $2$-cocycle $\beta_2$
   satisfying $\beta_2(c, c) = -1$ on the central commutator involution
   $c = (0, 0, 1) = [(1, 0, 0), (0, 1, 0)]$, and let $R_+$ be its four-dimensional irreducible
   Schrodinger $\beta_2$-representation. Both in the symmetric Tannakian category
   $\mathrm{Rep}_{\mathbb{C}}(K_{32})$ of rank $20$ and in the nondegenerate non-symmetric
   (modular) Drinfeld center $\mathcal{Z}(\mathrm{Vec}_{K_{32}})$ of rank $352$, the conjugation
   algebra $X = \mathrm{End}_{\mathbb{C}}(R_+)$ is connected, separable, and Azumaya of exact
   Morita order $2$ ($X \otimes_{\mathcal{B}} X \sim_{\mathrm{M}} \mathbf{1}$ and
   $X \not\sim_{\mathrm{M}} \mathbf{1}$), admits no Morita-equivalent algebra $Y$ (separable or
   not) simultaneously connected and isomorphic to $Y^{\mathrm{op}}$ (or to
   $Y^{\mathrm{rev\text{-}op}}$ in $\mathcal{Z}(\mathrm{Vec}_{K_{32}})$), and achieves sharp minimum
   anti-automorphic unit multiplicity $\mu_{\min} = 2$ on the separable algebra
   $Z = \mathrm{End}_{\mathbb{C}}(R_+ \oplus R_-)$.
2. **Morita monoid, twisted Frobenius-Schur dichotomy, central-commutator obstruction, $K_{512}$,
   and infinite Heisenberg parity dichotomy (Theorems 2.1 and 1.2-1.4):** We prove the Morita
   monoid congruence and Azumaya order-$2$ criterion in arbitrary $\mathcal{B}$, characterize
   connected anti-automorphic representatives in $\mathrm{Rep}_{\mathbb{C}}(G)$ for any sign
   $2$-cocycle via twisted self-duality and signed twisted bilinear forms, deduce the general
   central-commutator obstruction in $\mathrm{Rep}_{\mathbb{C}}(G)$ and $\mathcal{Z}(\mathrm{Vec}_G)$,
   construct an order-$512$ two-mode group $K_{512}$ obstructing all $512$ centralizers uniformly,
   and establish a sharp even/odd parity dichotomy for $K(k)$ of order $4 k^3$ across all $k \ge 1$.
3. **Strict order-$32$ minimality and automatic anti-automorphicity (Theorems 1.5-1.6):** Across
   all finite groups $G$ with $|G| < 32$ and all two-torsion cocycles in
   $Z^2(G, \mathbb{C}^{\times})$, every Morita class $[\mathrm{End}_{\mathbb{C}}(R)]$ in
   $\mathrm{Rep}_{\mathbb{C}}(G)$ admits a connected separable Azumaya representative isomorphic to
   its opposite (with $H^2(G, \mathbb{C}^{\times})[2] = 1$ whenever $4 \nmid |G|$ and automatic
   twisted self-duality in dimensions $\le 2$). Automatic anti-automorphicity likewise holds for all
   finite abelian groups, all pointed connected algebras inducing involutive Davydov-Nikshych
   orthogonal reflections in nondegenerate $\mathrm{Vec}_A^{(1, c)}$, and $[\mathrm{Cliff}_1]$ in
   $\mathrm{sVec}_{\mathbb{C}}$. Determining the minimum rank and Frobenius-Perron dimension over
   all obstructed symmetric and modular categories remains open.

## Exported Theorems

All proofs live in [`Mathoverflow382559.lean`](Mathoverflow382559.lean) (`7,380` lines, `2` Mathlib
imports, public definitions from `BraidedFusionCat` at
[`Mathoverflow382559.lean#L13`](Mathoverflow382559.lean#L13) and `MoritaEquiv` at
[`Mathoverflow382559.lean#L459`](Mathoverflow382559.lean#L459) to `K32` at
[`Mathoverflow382559.lean#L629`](Mathoverflow382559.lean#L629) and `PointedConnectedAlg` at
[`Mathoverflow382559.lean#L655`](Mathoverflow382559.lean#L655), `9` exported theorems, zero
`sorry`, zero `decide` or `native_decide`, depending strictly on `propext`, `Classical.choice`, and
`Quot.sound`):

| Theorem | Source line | Role |
| :--- | :--- | :--- |
| `Mathoverflow382559.morita_monoid_and_azumaya_foundations` | [`Mathoverflow382559.lean#L6965`](Mathoverflow382559.lean#L6965) | Theorem 2.1: Morita monoid laws, braided tensor congruence, and Azumaya order-$2$ criterion |
| `Mathoverflow382559.mathoverflow_382559` | [`Mathoverflow382559.lean#L7025`](Mathoverflow382559.lean#L7025) | Theorem 1.1(1): affirmative resolution in symmetric rank-$20$ $\mathrm{Rep}_{\mathbb{C}}(K_{32})$ with $\mu_{\min} = 2$ |
| `Mathoverflow382559.modular_mathoverflow_382559` | [`Mathoverflow382559.lean#L7048`](Mathoverflow382559.lean#L7048) | Theorem 1.1(2): modular non-symmetric rank-$352$ resolution in $\mathcal{Z}(\mathrm{Vec}_{K_{32}})$ forbidding $Y^{\mathrm{op}}$ and $Y^{\mathrm{rev\text{-}op}}$ |
| `Mathoverflow382559.k512_uniform_centralizer_strengthening` | [`Mathoverflow382559.lean#L7083`](Mathoverflow382559.lean#L7083) | Theorem 1.3: uniform all-$512$-centralizer obstruction on $K_{512}$ and $K_{32}$ contrast |
| `Mathoverflow382559.rep_connected_antiautomorphic_iff` | [`Mathoverflow382559.lean#L7157`](Mathoverflow382559.lean#L7157) | Theorem 1.2(1): twisted Frobenius-Schur dichotomy and $\mathrm{Rep}_{\mathbb{C}}(G)$ criterion |
| `Mathoverflow382559.central_commutator_obstruction` | [`Mathoverflow382559.lean#L7180`](Mathoverflow382559.lean#L7180) | Theorem 1.2(2): general central-commutator obstruction in $\mathrm{Rep}_{\mathbb{C}}(G)$ and $\mathcal{Z}(\mathrm{Vec}_G)$ |
| `Mathoverflow382559.heisenberg_family_parity_dichotomy` | [`Mathoverflow382559.lean#L7215`](Mathoverflow382559.lean#L7215) | Theorem 1.4: all-($k \ge 1$) parity dichotomy for $K(k)$ of order $4 k^3$ |
| `Mathoverflow382559.sharp_order_32_minimality` | [`Mathoverflow382559.lean#L7298`](Mathoverflow382559.lean#L7298) | Theorem 1.5: low-degree duality, $4 \nmid \lvert G \rvert$ triviality, and strict minimality of $\lvert G \rvert = 32$ |
| `Mathoverflow382559.automatic_antiautomorphicity_regimes` | [`Mathoverflow382559.lean#L7339`](Mathoverflow382559.lean#L7339) | Theorem 1.6: automatic anti-automorphicity for abelian groups, pointed reflections, and $\mathrm{Cliff}_1 \in \mathrm{sVec}_{\mathbb{C}}$ |

## Building and Independent Verification

The toolchain is pinned to `leanprover/lean4:v4.35.0-rc2` with Mathlib `v4.35.0-rc2` (see
[`lean-toolchain`](lean-toolchain) and [`lakefile.toml`](lakefile.toml)).

```bash
lake exe cache get
lake build
./scripts/check-lean-sources.py
./scripts/verify-comparator.sh
bundle exec ruby scripts/validate-formalization.rb formalization.yaml
bundle exec ruby test/validate_formalization_test.rb
```

Independent statement-and-axiom verification is configured in [`comparator.json`](comparator.json)
comparing [`Challenge.lean`](Challenge.lean) against [`Solution.lean`](Solution.lean) with
[`leanprover/comparator`](https://github.com/leanprover/comparator) and Nanoda kernel checking
enabled. Metadata follows [`formalization.yaml`](formalization.yaml) (`v0.4`) for submission via
the [Palomar Registry](https://submit.palomar-registry.org/).

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the Apache License
2.0 ([`LICENSE`](LICENSE)).
