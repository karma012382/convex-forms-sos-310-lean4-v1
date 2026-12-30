# Convex Ternary Decics Are Sums of Squares

**Kangsu Kim · KΛRMA Research · [ORCID 0009-0003-3133-8151](https://orcid.org/0009-0003-3133-8151)**  
Research contact · <KARMA082@proton.me>  
Version 1.0.0 · Code and data MIT · Paper and documentation CC BY 4.0

Every convex homogeneous polynomial of degree ten in three real variables is a finite sum of squares of real homogeneous quintics. Mao and Wang write in [Remark 6.2 of arXiv:2612.18636](https://arxiv.org/pdf/2612.18636#page=12) that “determining the smallest pair (n,2d) for which C_{n,2d} ⊈ Σ_{n,2d} remains open.” Here C_{n,2d} and Σ_{n,2d} are the convex forms and the sums of squares in n variables of degree 2d. They call (3,8), (4,6) and (5,4) “the next unexplored low-dimensional cases”. Following the companion results on these three cases, we settle the next open case for ternary forms, (3,10). The Lean 4 proof includes singular forms and a quantitative correction in balanced coordinates.

At degree twelve, two exact dual certificates show that averaging over a single plane falls short of what this argument needs. The general SOS question for convex ternary forms of degree twelve remains open.

[Five-page manuscript](paper/main.pdf) · [Source](paper/main.tex) · [Theorem](lean/ConvexDecic310.lean) · [Verifier](verify.py)

## Check the distribution

Extract `convex-forms-sos-310-lean4-v1.zip` and run these commands from the package root before rebuilding. The hash list covers every file except itself.

```sh
sha256sum -c SHA256SUMS.txt
python -I -B -X utf8 verify.py
python -I -B -X utf8 verify.py --force-fail
```

Use Python 3.10 or later with assertions enabled. The normal run ends in
`FloatOps=0 BAD=0 EXIT=0`. The last command intentionally changes one entry
in each certificate in memory and must end in `BAD=3 EXIT=1`.

The verifier reads `sos1.json` in the row order in Section 4. It checks 124 pivots,
shift invariance, the pure-power average and the balanced correction. It also
tests removal of one row and column at a time with all other entries fixed.
No such deletion preserves the shifts.

The degree-twelve tests expand each dual to 1542 keys. They verify all 397
column sums by spherical moments and test positive definiteness at indices
from -12 to 12. The first certificate stores s, h and [t, v...] in `S`, `h`
and `z`. The second stores s as `mu_num / mu_den`, t as the implicit value
one, and v as `z / S_Z`. Both use `W` rows [a, h, i, j, m, weight] with the
second index h independent of the scale. The stronger bound is 49/50.
Section 5 gives the mathematical argument. Only the degree-ten result is formalized.

## Build and audit the proof

From the package root with Elan, Git and a POSIX shell, run

```sh
cd lean
export LEAN_NUM_THREADS=1
lake exe cache get
lake build
lake env lean -j1 AxiomCheck.lean
lake env leanchecker -v ConvexDecic310
```

The first build downloads dependencies. Lean and Mathlib are pinned to 4.35.0.
`AxiomCheck.lean` inspects declarations of the 28 modules for dependencies
outside `propext`, `Classical.choice` and `Quot.sound`.

| Entry point | Content |
| --- | --- |
| `convex_decic3_sos_explicit` | Finite real quintic squares under homogeneity and convexity |
| `corrected_sos` | Subtraction of a multiple of the spherical mean in balanced coordinates |
| `decic_margin` | The correction ratio exceeds 115/100000 |
| `Real`, `Binary`, `Finite` | Positive lift, balancing, plane factorization and polarization |
| `Fourier`, `Gram`, `Transfer` | Degree-five transfer and integer square identities |
| `Rule`, `SphereA`, `SphereB`, `Avg`, `Frame`, `SOS` | Positive cubature, averaged identity and pullback |

To rebuild the manuscript from the package root, run
`cd paper && pdflatex main.tex && pdflatex main.tex`.

## Related work and licenses

Hilbert proved that every nonnegative ternary form of degree at most four is a sum of squares and that this fails from degree six on. Blekherman proved that convex forms in sufficiently many variables need not be sums of squares, and Saunderson gave an explicit quartic in 272 variables. For ternary sextics, Zhu, Wei, Zou and Nie and, separately, Mao and Wang proved that convexity suffices.

See [Hilbert](https://doi.org/10.1007/BF01443605), [Blekherman](https://arxiv.org/abs/0910.0656),
[Saunderson](https://arxiv.org/abs/2105.08432), [Zhu, Wei, Zou and Nie](https://github.com/erenup/convex-ternary-sextics-sos)
and [Mao and Wang](https://arxiv.org/abs/2612.18636).

[Quaternary sextics](https://doi.org/10.5281/zenodo.25703147) and
[quinary quartics and ternary octics](https://doi.org/10.5281/zenodo.25673474)
provide the companion cases. We adapt the balancing, binary factorization
and arithmetic proof structure from the quaternary sextic project.
The decic uses a signed scalar normal, an odd index, new coefficient matrices
and a different averaging rule.

See [CITATION.cff](CITATION.cff), the [MIT License](LICENSE) for code,
configuration and coefficients, and [CC BY 4.0](LICENSE-PAPER) for the
manuscript and documentation.

## AI-Assistance Disclosure

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.

## Contact

If you build on these results, please cite this release and let us know: https://thebenchmarque.com/karma-research#krForm
