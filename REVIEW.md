# Adversarial review

The claim is the exact fixed cell (mathcal F(4,3)) of the published
Question 1. It is not an answer for arbitrary (d,n), weighted data
selection, or the distinct-without-replacement model.

## Attempts to break the result

1. **Could the upper bound only hold for simplex-shaped data?**
   No. At an empirical mean, vary only the nonnegative weights under
   fixed mean and normalization. A null direction in the five scalar
   constraints eliminates an atom without increasing variance; choosing
   along that one-sided feasible step preserves actual support points.
   This does not assume affine independence of the original dataset.
2. **Are the three probability regimes exhaustive, including equality?**
   Balanced includes (p_1=5/18). The repeated-anchor case includes
   (p_1=4/9); mixed anchors include (p_2=1/6). Otherwise four
   masses strictly less than (1/6) force (a>1/3), and denominators
   in the moderate branch are strictly positive. Zero-mass padding
   uses real support points, not artificial selectable locations.
3. **Could LP tolerances be concealing infeasibility or boundary holes?**
   LP was used only for discovery. The distributed rational data are
   checked at every vertex. Each leaf must have one common offset,
   not five independent offsets. That makes exact interpolation valid.
   The two-demand transportation argument covers the whole sorted
   domain, and the midpoint step covers both coefficient orderings
   including the tie. For a certificate with a zero coordinate, the
   moment equation and positivity give zero mass to every count using
   that coordinate. The code includes an exact scalar cutoff control.
4. **Was the moderate law assumed normalized before proving it?**
   No. Compute light and crossing moments first. The heavy diagonal
   discrepancy is (4(N-1)) and the total discrepancy is (9(N-1)).
   They coincide, forcing (N=1). The positivity proof is independent
   of this equality. A separate exact replay tests the moment equation
   on rational moderately-heavy profiles.
5. **Does the anchor draw require conditioning on the anchors?**
   No: its law depends on expected anchor counts only. Independence
   gives the cross term (-4|mathbb E U|^2/5). The mixed-pair
   variance (3|x_1-x_2|^2/16) cancels the deterministic terms.
   Rational scalar controls include the mass cutoffs themselves.
6. **Can a repeated light give a better lower-bound selection?**
   For fixed heavy count (k), (sum c_i^2ge3-k), attained by
   distinct lights because at most three are needed. Exact replay
   enumerates all 35 count triples, not just the four optimal patterns.
   The irrational mass is used only in a limit of actual finite
   multisets. The signed coordinate representation respects dimension 4.
7. **Which part is new?**
   The lower value and deformed-simplex mechanism are prior work,
   explicitly cited. The matching upper law is the contribution here.
   Searches by question, parameter cell, and numerical value did not
   locate a matching prior upper bound. This audit is not a novelty
   guarantee or external peer review.

## Independent attack paths

- Tested the fixed-mass SDP from the existing minimax formulation and
  inspected candidate extremal masses and Gram ranks. Floating-point
  output was not used to infer either an exact value or universal bound.
- The pair-then-draw route gave the earlier (1+5/18) bound; a fixed
  anchor and two reweighted independent draws improve it but do not
  reach the obstruction. The two-anchor cancellation and the
  one-moderate-atom moments resolved the difficult skewed masses.
- Testing a single affine moment certificate on the entire balanced
  polytope did not reach the target bound. Subdivision of just one root
  into four cells supplied the rational slack needed for exact replay.
