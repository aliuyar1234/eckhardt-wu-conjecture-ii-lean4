# Finite decomposition rank without polynomial growth

Ali Uyar · Independent Researcher, Austria · [ORCID](https://orcid.org/0009-0005-7490-8446) · December 27, 2026

[Preprint](PAPER.pdf) · [LaTeX source](PAPER.tex) · [DOI](https://doi.org/10.5281/zenodo.25697868) · [Project page](https://aliuyar.dev/math/eckhardt-wu-conjecture-ii/) · [Verification](VERIFICATION.md)

There is a finitely generated elementary amenable group $G$ of exponential growth with

$$
\operatorname{dr} C^*_\lambda(G)=\operatorname{dr} C^*(G)=1.
$$

This disproves [Eckhardt–Wu Conjecture II](https://arxiv.org/pdf/2408.07223v2#page=3) and answers [Problem LXXXVI of Schafhauser, Tikuisis and White](https://arxiv.org/pdf/2506.10902v2#page=74) negatively. The example answers [Eckhardt–Gillaspy–McKenney Question 7.1](https://arxiv.org/pdf/1706.04142#page=23) affirmatively. That question asks whether such a group can fail to be virtually nilpotent.

## Construction

Write $G=H\rtimes_\alpha\mathbb Z$. The group $H$ is built from finite alternating groups. Two choices at each step of the shift give $2^n$ distinct words of length $n$. On any finite subset of $H$, a single group element implements the shift by conjugation.

Two towers of projections of heights $k$ and $k+1$ join these local conjugations. Matching characters of a finite abelian group accounts for the part left over after closing the first tower. The resulting approximation has two order-zero colours and a return map contractive on the whole direct sum.

## Proof and scope

Start with [`eckhardt_wu_counterexample`](https://github.com/aliuyar1234/eckhardt-wu-conjecture-ii-lean4/blob/ac7b85ff3b59bf5ce78ef59485b618465585c62d/Audit.lean#L12-L73) in [Audit.lean](Audit.lean). The theorem gives the group, the growth estimates, the universal property of the regular completion and the decomposition-rank upper bound for both the regular algebra and every full realization.

The paper proves the lower bound using the quotient onto $C(\mathbb T)$ and identifies $H$ with Hall’s universal locally finite group. These two steps are separate from the formal theorem. Appendix B maps the proof to the [Lean modules](EW/).

## Reproduction

In a fresh Linux checkout with Git, Bash, Python 3 and [Elan](https://github.com/leanprover/elan), run the following from the repository root.

```sh
lake exe cache get
bash verify.sh
```

[Verification details](VERIFICATION.md) include all 111 input hashes, the individual checks and the recorded kernel replay. To typeset the preprint, run `tectonic PAPER.tex`.

AI coding agents operated by Ali Uyar assisted with mathematical development, Lean formalization, computation, testing and exposition. Independent human peer review is pending.

[MIT license](LICENSE)
