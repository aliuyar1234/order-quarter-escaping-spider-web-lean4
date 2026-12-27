# An escaping set without a spider’s web at order one quarter

Ali Uyar · 27 December 2026

[Preprint](PAPER.pdf) · [LaTeX](PAPER.tex) · [DOI](https://doi.org/10.5281/zenodo.25695903) · [Project page](https://aliuyar.dev/math/order-quarter-escaping-spider-web/) · [Verification](VERIFICATION.md)

There is a transcendental entire function of order exactly $1/4$ and an unbounded connected open set $U$ on which every orbit visits the closed disk of radius 3 about zero infinitely often. Every bounded open set meeting $U$ therefore has a nonescaping point on its boundary.

This answers [Bergweiler–Rempe, Question 7.42(b) and (c)](https://arxiv.org/abs/2507.11370) negatively and disproves [Nicks–Rippon–Stallard, Conjecture 3.3](https://doi.org/10.1093/imrn/rnaa020). **Question 7.42(a) remains open here.** The argument does not show that the escaping set is disconnected.

## Public statements

Here $I(f)$ is the escaping set, $J(f)$ is the Julia set and $Q(f)$ is the quite fast escaping set. The last three statements negate universal assertions about transcendental entire functions of order below $1/2$.

| Lean declaration | Result |
| --- | --- |
| [`orderQuarterObstruction`](Audit.lean#L16-L32) | A single function of order $1/4$ has $M(r,f)>1$ for $r\ge3$ and the return property above. No sequence of bounded open sets with boundaries in $I(f)$ covers the plane. The iterates are normal on every bounded open set with uniformly escaping boundary. |
| [`q742b`](Audit.lean#L43-L50) | $I(f)$ need not be a spider’s web. |
| [`q742c`](Audit.lean#L56-L66) | There need not exist a bounded simply connected domain meeting $J(f)$ on whose boundary the iterates tend uniformly to infinity. |
| [`nrs33`](Audit.lean#L78-L89) | $Q(f)$ need not contain a spider’s web. |

## Reproduce the checks

Use a fresh checkout with Git, Elan, Bash, grep and `sha256sum` available. The toolchain and Lake manifest pin Lean 4.37.0 and Mathlib v4.37.0. Fetch the pinned dependencies and Mathlib cache before running the script.

```sh
lake exe cache get
./verify.sh
lake env leanchecker Audit
```

The script writes to `logs/`. The final command is a separate targeted replay. To run the compilation and replay commands individually after fetching the cache, use

```sh
export LEAN_NUM_THREADS=2
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
lake env lean -DautoImplicit=false -DwarningAsError=true CheckStatements.lean
lake env leanchecker
lake env leanchecker -v
lake env leanchecker Audit
```

The [verification record](VERIFICATION.md) includes the source scan, hashes and the exact axiom and statement checks. To regenerate the paper, run `tectonic PAPER.tex`.

## Construction and attribution

The [ordinary polynomial step](Audit/Routes.lean) supplies a path at the last step of a finite block using only the output disk. A [return step](Audit/Return342.lean) then sends this disk through a fixed bounded region and into the next block. [WebStages](Audit/WebStages.lean) proves that a component of the interior of the repeated-return set is unbounded. [Boundary342](Audit/Boundary342.lean) and [NRS342](Audit/NRS342.lean) give the normality and escape implications.

The project reuses 84 MIT-licensed modules from [Ali Uyar’s earlier order-quarter construction](https://github.com/aliuyar1234/baker-conjecture-order-quarter-lean4/tree/cfb32252ffc05c61b843074f390dfeeb5bf0e9be) with imports qualified. The [paper](PAPER.pdf) lists the 18 new or adapted proof modules, including the public audit. The original [MIT license](LICENSE) is retained.

AI coding agents operated by Ali Uyar assisted with mathematical development, Lean formalization, testing and exposition. Independent human peer review is pending.
