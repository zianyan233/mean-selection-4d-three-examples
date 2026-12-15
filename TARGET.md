# Lane 42 — Three-example mean selection in four dimensions

**Version of record:** Steve Hanneke, Shay Moran, Alexander Shlimovich, and Amir
Yehudayoff, *Open Problem: Data Selection for Regression Tasks*, COLT 2025,
Proceedings of Machine Learning Research 291, 6225–6229.
[Proceedings record](https://proceedings.mlr.press/v291/hanneke25e.html);
[proceedings PDF, §2, internal page 2](https://raw.githubusercontent.com/mlresearch/v291/main/assets/hanneke25e/hanneke25e.pdf#page=2).

**Published Question 1 (verbatim, formula typesetting normalized):**

> Question 1 (Mean Estimation in $\mathbb R^d$) What is the value of
> $\mathcal F(d,n)=\sup_{D\subseteq\mathbb R^d} L_D^\star(n)/L_D^\star$,
> for fixed $d>1$ and $n>1$?

**Locked fixed parameters:** $d=4$, $n=3$. Here $D$ is a finite multiset;
$L_D$ is the average squared Euclidean loss, $L_D^\star$ its minimum
over $\mathbb R^4$, and $L_D^\star(3)$ its minimum over averages of three
points of the support with repetition allowed. The ratio is taken only
for $L_D^\star>0$; if $L_D^\star=0$, selecting the sole distinct point is exact.
The requested value is the full supremum for these parameters, not the
optimum over a restricted dataset family and not every cell of Question 1.

**Phase 0 audit (2026-12-15):** Compared the 122-entry supplied repository
inventory, the explicit sprint exclusions, and visible sibling targets.
Lane 22 addresses weighted vector-valued regression (Question 4), not
unweighted mean selection (Question 1). Targeted searches for the exact
$(4,3)$ cell found lower and upper bounds, but no determination. See
[Dewasurendra, *The Dimension Barrier in Mean Data Selection*](https://github.com/andotheror/dimension-barrier-mean-data-selection)
and [Huang, *Exact Data Selection: Low Dimensions and Budget Two*](https://doi.org/10.5281/zenodo.21712106).
This excludes located public results, not unindexed work.
