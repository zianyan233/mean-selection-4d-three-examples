import MeanSelection43.Moments
import MeanSelection43.Algebra
import MeanSelection43.Cover

namespace MeanSelection43
open scoped BigOperators

theorem balanced_select {d : ℕ} (p : Fin 5 → ℝ) (x : Fin 5 → Fin d → ℝ)
    (nn : 0 ≤ p 4) (h01 : p 1 ≤ p 0) (h12 : p 2 ≤ p 1)
    (h23 : p 3 ≤ p 2) (h34 : p 4 ≤ p 3) (cap : p 0 ≤ 5/18)
    (hs : ∑ i, p i = 1) (hc : ∀ j, ∑ i, p i * x i j = 0) :
    ∃ k, lossSum x k ≤ (46/25 : ℝ) * energy p x := by
  obtain ⟨l, a, hn, h1, hp⟩ := balanced_cover p nn h01 h12 h23 h34 cap hs
  exact balanced_leaf_select l a p x hn h1 hp hc

#print axioms balanced_select
end MeanSelection43
