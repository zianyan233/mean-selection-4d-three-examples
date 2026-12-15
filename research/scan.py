"""Floating-point exploration only: each fixed-mass value is a 4x4 SDP."""
from itertools import combinations_with_replacement
import argparse
import numpy as np
import cvxpy as cp
from scipy.linalg import null_space
from scipy.optimize import minimize

COUNTS = np.array([np.bincount(c, minlength=5)
                   for c in combinations_with_replacement(range(5), 3)])
B = cp.Variable((4, 4), symmetric=True)
rho = cp.Variable()
Q = cp.Parameter((35, 16))
problem = cp.Problem(cp.Maximize(rho),
                     [B >> 0, cp.trace(B) == 1,
                      Q @ cp.reshape(B, (16,), order="C") >= rho])

def solve(p, witness=False):
    U = null_space(np.sqrt(p)[None, :])
    w = (COUNTS / (3*np.sqrt(p))) @ U
    Q.value = np.einsum("ni,nj->nij", w, w).reshape((35, 16))
    rho0 = problem.solve(solver="CLARABEL", tol_gap_abs=1e-9,
                         tol_feas=1e-9, tol_gap_rel=1e-9)
    if witness:
        return rho0, U @ B.value @ U.T, np.linalg.eigvalsh(B.value)
    return rho0

def from_logits(z):
    z = np.r_[z, 0.]
    q = np.exp(z-max(z))
    return q / q.sum()

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--random", type=int, default=140)
    ap.add_argument("--starts", type=int, default=4)
    args = ap.parse_args()
    rng = np.random.default_rng(4203)
    r = np.sqrt(13)
    a = (35-2*r)/69
    starts = [np.full(5, 0.2), np.r_[a, np.full(4, (1-a)/4)]]
    for alpha in (.22, .55, 1., 2., 5., 20.):
        starts.extend(p for p in rng.dirichlet(np.full(5,alpha), args.random//6)
                      if min(p) >= .0001)
    pairs = sorted([(solve(p), p) for p in starts], key=lambda item: -item[0])
    print(f"SDPs in screen: {len(pairs)}")
    for v, p in pairs[:args.starts]:
        fit = minimize(lambda z: -solve(from_logits(z)), np.log(p[:4]/p[4]),
                       method="Nelder-Mead",
                       options={"maxiter": 500, "xatol": 5e-7, "fatol": 5e-10})
        q = from_logits(fit.x)
        val, mat, ev = solve(q, True)
        print("screen %.10f -> %.12f, masses %s, eigenvalues %s, converged=%s"
              % (v, val, np.array2string(q,precision=9),
                 np.array2string(ev,precision=8),fit.success),
              flush=True)

if __name__ == "__main__":
    main()
