import MeanSelection43.Checks

namespace MeanSelection43
open scoped BigOperators

/-- Contract a second-moment matrix with any centered scalar coordinate. -/
theorem contract {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (w : κ → ℝ) (K : κ → ι → ℝ) (p z x : ι → ℝ) (C : ℝ)
    (hcenter : ∑ i, p i * x i = 0)
    (hm : ∀ i j, ∑ k, w k * K k i * K k j =
       (if i = j then C * p i else 0) + p i * z j + z i * p j) :
    ∑ k, w k * (∑ i, K k i * x i)^2 = C * (∑ i, p i * (x i)^2) := by
  classical
  calc
    _ = ∑ k, ∑ i, ∑ j, (w k * K k i * K k j) * (x i * x j) := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [pow_two, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ i, ∑ j, (∑ k, w k * K k i * K k j) * (x i * x j) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = (∑ i, ∑ j, (if i = j then C * p i else 0) * (x i * x j)) +
        (∑ i, ∑ j, (p i * x i) * (z j * x j)) +
        (∑ i, ∑ j, (z i * x i) * (p j * x j)) := by
      simp only [hm, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      have hleft : (∑ i, ∑ j, (if i = j then C * p i else 0) * (x i * x j)) =
          C * ∑ i, p i * x i ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp [ite_mul, pow_two, mul_assoc]
      rw [hleft]
      simp only [← Finset.mul_sum, ← Finset.sum_mul, hcenter, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]

/-- Real second moments obtained by mixing the certified rational laws in a leaf. -/
theorem real_leaf_moments (l : Fin 7) (a p : Fin 5 → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    (hp : ∀ i, p i = ∑ v, a v * (masses l v i : ℝ)) :
    ∃ w : Fin 35 → ℝ, (∀ k, 0 ≤ w k) ∧ (∑ k, w k) = 1 ∧
      ∀ i j, (∑ k, w k * (counts k i : ℝ) * (counts k j : ℝ)) =
        (if i = j then (46/25 : ℝ) * p i else 0) +
          p i * (offsets l j : ℝ) + (offsets l i : ℝ) * p j := by
  let w : Fin 35 → ℝ := fun k => ∑ v, a v * (laws l v k : ℝ)
  have hn (v : Fin 5) (k : Fin 35) : 0 ≤ (laws l v k : ℝ) := by
    exact_mod_cast (vertices_valid l v).1 k
  have h1 (v : Fin 5) : (∑ k, (laws l v k : ℝ)) = 1 := by
    exact_mod_cast (vertices_valid l v).2.1
  have hm (v i j : Fin 5) :
      (∑ k, (laws l v k : ℝ) * (counts k i : ℝ) * (counts k j : ℝ)) =
        (if i = j then (46/25 : ℝ) * (masses l v i : ℝ) else 0) +
          (masses l v i : ℝ) * (offsets l j : ℝ) +
          (offsets l i : ℝ) * (masses l v j : ℝ) := by
    by_cases h : i = j
    · simp only [h, ite_true]
      have hh := (vertices_valid l v).2.2 j j
      simp at hh
      have hcast := congrArg (fun u : ℚ => (u : ℝ)) hh
      push_cast at hcast
      exact hcast
    · simp only [h, ite_false]
      have hh := (vertices_valid l v).2.2 i j
      simp only [h, ite_false] at hh
      exact_mod_cast hh
  refine ⟨w, fun k => Finset.sum_nonneg fun v _ => mul_nonneg (ha v) (hn v k), ?_, ?_⟩
  · dsimp [w]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, h1, mul_one, hs]
  · intro i j
    calc
      _ = ∑ v, a v * (∑ k, (laws l v k : ℝ) *
                              (counts k i : ℝ) * (counts k j : ℝ)) := by
        simp only [w, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by
        by_cases h : i = j <;>
          simp only [hm, hp, h, ite_true, ite_false, zero_add, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib] <;>
          apply Finset.sum_congr rfl <;> intro v _ <;> ring

def energy {d : ℕ} (p : Fin 5 → ℝ) (x : Fin 5 → Fin d → ℝ) : ℝ :=
  ∑ j, ∑ i, p i * (x i j)^2

def lossSum {d : ℕ} (x : Fin 5 → Fin d → ℝ) (k : Fin 35) : ℝ :=
  ∑ j, (∑ i, (counts k i : ℝ) * x i j)^2

theorem balanced_leaf_select {d : ℕ} (l : Fin 7) (a p : Fin 5 → ℝ)
    (x : Fin 5 → Fin d → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    (hp : ∀ i, p i = ∑ v, a v * (masses l v i : ℝ))
    (hc : ∀ j, ∑ i, p i * x i j = 0) :
    ∃ k, lossSum x k ≤ (46/25 : ℝ) * energy p x := by
  obtain ⟨w, hw, hw1, hm⟩ := real_leaf_moments l a p ha hs hp
  have hmean : ∑ k, w k * lossSum x k = (46/25 : ℝ) * energy p x := by
    simp only [lossSum, energy, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simpa only [Finset.mul_sum] using
      contract w (fun k i => counts k i) p (fun i => offsets l i)
        (fun i => x i j) (46/25) (hc j) hm
  by_contra! h
  have E : ∀ k, w k * ((46/25 : ℝ) * energy p x) ≤ w k * lossSum x k :=
    fun k => mul_le_mul_of_nonneg_left (le_of_lt (h k)) (hw k)
  obtain ⟨k, hk⟩ : ∃ k, 0 < w k := by
    by_contra! hh
    have hz (k) : w k = 0 := le_antisymm (hh k) (hw k)
    simp [hz] at hw1
  have hlt := Finset.sum_lt_sum (fun j _ => E j)
     ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_left (h k) hk⟩
  rw [← Finset.sum_mul, hw1, one_mul, hmean] at hlt
  exact (lt_irrefl _ hlt)

#print axioms balanced_leaf_select
end MeanSelection43
