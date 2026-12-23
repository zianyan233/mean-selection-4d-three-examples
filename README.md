# The sharp three-example mean-selection constant in four dimensions

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25554459.svg)](https://doi.org/10.5281/zenodo.25554459)

For the fixed parameters (d=4,n=3) in [COLT 2025 Question 1](https://proceedings.mlr.press/v291/hanneke25e.html),
the exact loss ratio is

[
mathcal F(4,3)=1+rac{11-sqrt{13}}{36}=1.2054013534ldots.
]

The matching upper bound treats all finite multisets in (mathbb R^4),
not only simplex-symmetric examples. It combines seven exact rational
moment certificates with two explicit selection laws. The lower bound
is Pahan Dewasurendra's deformed-simplex construction; the paper derives
it in coordinates and handles approximation by finite multisets.

| Artifact | Scope |
|---|---|
| [Paper](paper/main.pdf) · [LaTeX](paper/main.tex) | Full proof, with exact certificate as a supplement |
| [Target](TARGET.md) · [Review](REVIEW.md) · [Status](STATUS.md) | Source, proof audit, and acceptance state |
| [Exact certificate](verification/balanced_certificate.json) · [Replay](verification/check.py) · [Log](verify.log) | All rational laws and 875 second-moment entries; exact quadratic-field checks |
| [Lean](lean/MeanSelection43.lean) · [Build log](lean/build.log) | Lean 4 + Mathlib audit of the certificate and proof kernels |
| [Exploration](research/) | Optional floating-point discovery; not used as proof |

### Replay

```sh
python3 verification/check.py
python3 verification/emit_lean.py | diff - lean/MeanSelection43/Certificate.lean
python3 verification/emit_cover.py | diff - lean/MeanSelection43/Cover.lean
(cd lean && lake exe cache get)   # optional Mathlib cache, on a fresh checkout
python3 lean/build_lock.py
tectonic --outdir paper paper/main.tex
```

The Lean wrapper uses the shared sprint lock. The written proof includes
variance-nonincreasing support reduction and the finite-multiset limit,
rather than claiming a corpus-wide formalization of Question 1.
This is a local, unrefereed research note. Nothing has been submitted.
