STATUS: SOLVED

Fixed cell: Question 1, d=4 and n=3, Hanneke–Moran–Shlimovich–Yehudayoff,
COLT 2025, PMLR 291. The exact ratio is 1 + (11 − √13)/36.

- Full proof: `paper/main.pdf` and its exact supplementary certificate.
  The new upper bound matches the previously known deformed-simplex bound.
- Exact verification: `verify.log`; 35 laws, 875 matrix entries, 576
  balanced-profile controls, exact quadratic-field checks, and a rejected
  corrupted-certificate control.
- Lean 4 + Mathlib: `lean/build.log`; build executed under the shared sprint
  lock, no placeholders or errors, only standard axioms in the axiom audit.
  Lean checks the entire sorted balanced-mass region and the listed algebraic
  lemmas. The paper handles assembly, support reduction, and the empirical
  limit; it is not an end-to-end Lean statement over arbitrary finite datasets.
- `REVIEW.md` records the local adversarial review; no external peer review
  or publication is asserted. No push or email was performed.
