import MeanSelection43.Certificate

namespace MeanSelection43
open scoped BigOperators

set_option maxHeartbeats 0 in
/-- Geometric coverage: generated exact inverse matrices and linear branch tests. -/
theorem balanced_cover (p : Fin 5 → ℝ)
    (nonneg : 0 ≤ p 4) (h01 : p 1 ≤ p 0) (h12 : p 2 ≤ p 1)
    (h23 : p 3 ≤ p 2) (h34 : p 4 ≤ p 3) (hcap : p 0 ≤ 5/18)
    (hs : ∑ j, p j = 1) :
    ∃ l : Fin 7, ∃ a : Fin 5 → ℝ, (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧
        ∀ i, p i = ∑ v, a v * (masses l v i : ℝ) := by
  have hsum : p 0 + p 1 + p 2 + p 3 + p 4 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hs
  have supply0 : 0 ≤ 5/18 - p 0 := by linarith
  have supply1 : 0 ≤ (13/18) * (p 0 - p 1) := by linarith
  have supply2 : 0 ≤ (4/9) * (p 1 - p 2) := by linarith
  have supply3 : 0 ≤ (1/6) * (p 2 - p 3) := by linarith
  have demand4 : 0 ≤ (1/9) * (p 3-p 4) := by linarith
  have demand5 : 0 ≤ (7/18) * p 4 := by linarith
  by_cases cut0 : (1/9) * (p 3-p 4) ≤ 5/18 - p 0
  ·
    by_cases split4 : ((65/7) * (p 0) + (-25/7) * (p 1) + (-25/7) * (p 2) + (13/7) * (p 3) + (-9) * (p 4)) ≤ 0
    ·
      by_cases split6 : ((-65/7) * (p 0) + (25/7) * (p 1) + (-11/7) * (p 2) + (23/7) * (p 3) + (9) * (p 4)) ≤ 0
      ·
        have hn0 : 0 ≤ ((8) * (p 3) + (-8) * (p 4)) := by linarith
        have hn1 : 0 ≤ ((-130/7) * (p 0) + (50/7) * (p 1) + (50/7) * (p 2) + (-26/7) * (p 3) + (18) * (p 4)) := by linarith
        have hn2 : 0 ≤ ((72/7) * (p 0) + (-72/7) * (p 1)) := by linarith
        have hn3 : 0 ≤ ((54/7) * (p 1) + (-54/7) * (p 2)) := by linarith
        have hn4 : 0 ≤ ((65/7) * (p 0) + (-25/7) * (p 1) + (11/7) * (p 2) + (-23/7) * (p 3) + (-9) * (p 4)) := by linarith
        refine ⟨0, ![((8) * (p 3) + (-8) * (p 4)), ((-130/7) * (p 0) + (50/7) * (p 1) + (50/7) * (p 2) + (-26/7) * (p 3) + (18) * (p 4)), ((72/7) * (p 0) + (-72/7) * (p 1)), ((54/7) * (p 1) + (-54/7) * (p 2)), ((65/7) * (p 0) + (-25/7) * (p 1) + (11/7) * (p 2) + (-23/7) * (p 3) + (-9) * (p 4))], ?_, ?_, ?_⟩
        · intro i
          fin_cases i <;> first | exact hn0 | exact hn1 | exact hn2 | exact hn3 | exact hn4
        · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_succ, Matrix.cons_val_zero, add_zero]
          linarith
        · intro i
          fin_cases i <;> norm_num [Fin.sum_univ_succ, masses, Matrix.cons_val_succ, Matrix.cons_val_zero] <;> ring
      ·
        by_cases split8 : ((-65/7) * (p 0) + (-29/7) * (p 1) + (43/7) * (p 2) + (23/7) * (p 3) + (9) * (p 4)) ≤ 0
        ·
          have hn0 : 0 ≤ ((8) * (p 3) + (-8) * (p 4)) := by linarith
          have hn1 : 0 ≤ ((-130/7) * (p 0) + (50/7) * (p 1) + (-22/7) * (p 2) + (46/7) * (p 3) + (18) * (p 4)) := by linarith
          have hn2 : 0 ≤ ((72/7) * (p 0) + (-72/7) * (p 1)) := by linarith
          have hn3 : 0 ≤ ((65/7) * (p 0) + (29/7) * (p 1) + (-43/7) * (p 2) + (-23/7) * (p 3) + (-9) * (p 4)) := by linarith
          have hn4 : 0 ≤ ((72/7) * (p 2) + (-72/7) * (p 3)) := by linarith
          refine ⟨1, ![((8) * (p 3) + (-8) * (p 4)), ((-130/7) * (p 0) + (50/7) * (p 1) + (-22/7) * (p 2) + (46/7) * (p 3) + (18) * (p 4)), ((72/7) * (p 0) + (-72/7) * (p 1)), ((65/7) * (p 0) + (29/7) * (p 1) + (-43/7) * (p 2) + (-23/7) * (p 3) + (-9) * (p 4)), ((72/7) * (p 2) + (-72/7) * (p 3))], ?_, ?_, ?_⟩
          · intro i
            fin_cases i <;> first | exact hn0 | exact hn1 | exact hn2 | exact hn3 | exact hn4
          · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_succ, Matrix.cons_val_zero, add_zero]
            linarith
          · intro i
            fin_cases i <;> norm_num [Fin.sum_univ_succ, masses, Matrix.cons_val_succ, Matrix.cons_val_zero] <;> ring
        ·
          have hn0 : 0 ≤ ((8) * (p 3) + (-8) * (p 4)) := by linarith
          have hn1 : 0 ≤ ((-65/7) * (p 0) + (-29/7) * (p 1) + (43/7) * (p 2) + (23/7) * (p 3) + (9) * (p 4)) := by linarith
          have hn2 : 0 ≤ ((72/7) * (p 0) + (-72/7) * (p 1)) := by linarith
          have hn3 : 0 ≤ ((108/7) * (p 1) + (-108/7) * (p 2)) := by linarith
          have hn4 : 0 ≤ ((72/7) * (p 2) + (-72/7) * (p 3)) := by linarith
          refine ⟨2, ![((8) * (p 3) + (-8) * (p 4)), ((-65/7) * (p 0) + (-29/7) * (p 1) + (43/7) * (p 2) + (23/7) * (p 3) + (9) * (p 4)), ((72/7) * (p 0) + (-72/7) * (p 1)), ((108/7) * (p 1) + (-108/7) * (p 2)), ((72/7) * (p 2) + (-72/7) * (p 3))], ?_, ?_, ?_⟩
          · intro i
            fin_cases i <;> first | exact hn0 | exact hn1 | exact hn2 | exact hn3 | exact hn4
          · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_succ, Matrix.cons_val_zero, add_zero]
            linarith
          · intro i
            fin_cases i <;> norm_num [Fin.sum_univ_succ, masses, Matrix.cons_val_succ, Matrix.cons_val_zero] <;> ring
    ·
      have hn0 : 0 ≤ ((65/7) * (p 0) + (-25/7) * (p 1) + (-25/7) * (p 2) + (13/7) * (p 3) + (-9) * (p 4)) := by linarith
      have hn1 : 0 ≤ ((-130/7) * (p 0) + (50/7) * (p 1) + (50/7) * (p 2) + (30/7) * (p 3) + (10) * (p 4)) := by linarith
      have hn2 : 0 ≤ ((72/7) * (p 0) + (-72/7) * (p 1)) := by linarith
      have hn3 : 0 ≤ ((54/7) * (p 1) + (-54/7) * (p 2)) := by linarith
      have hn4 : 0 ≤ ((36/7) * (p 2) + (-36/7) * (p 3)) := by linarith
      refine ⟨3, ![((65/7) * (p 0) + (-25/7) * (p 1) + (-25/7) * (p 2) + (13/7) * (p 3) + (-9) * (p 4)), ((-130/7) * (p 0) + (50/7) * (p 1) + (50/7) * (p 2) + (30/7) * (p 3) + (10) * (p 4)), ((72/7) * (p 0) + (-72/7) * (p 1)), ((54/7) * (p 1) + (-54/7) * (p 2)), ((36/7) * (p 2) + (-36/7) * (p 3))], ?_, ?_, ?_⟩
      · intro i
        fin_cases i <;> first | exact hn0 | exact hn1 | exact hn2 | exact hn3 | exact hn4
      · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_succ, Matrix.cons_val_zero, add_zero]
        linarith
      · intro i
        fin_cases i <;> norm_num [Fin.sum_univ_succ, masses, Matrix.cons_val_succ, Matrix.cons_val_zero] <;> ring
  ·
    by_cases cut1 : (1/9) * (p 3-p 4) ≤ 5/18 - p 0 + (13/18) * (p 0-p 1)
    ·
      have hn0 : 0 ≤ ((-26) * (p 0) + (10) * (p 1) + (10) * (p 2) + (10) * (p 3) + (10) * (p 4)) := by linarith
      have hn1 : 0 ≤ ((27) * (p 0) + (-135/13) * (p 1) + (-135/13) * (p 2) + (-81/13) * (p 3) + (-189/13) * (p 4)) := by linarith
      have hn2 : 0 ≤ ((-576/91) * (p 1) + (360/91) * (p 2) + (216/91) * (p 3) + (72/13) * (p 4)) := by linarith
      have hn3 : 0 ≤ ((54/7) * (p 1) + (-54/7) * (p 2)) := by linarith
      have hn4 : 0 ≤ ((36/7) * (p 2) + (-36/7) * (p 3)) := by linarith
      refine ⟨4, ![((-26) * (p 0) + (10) * (p 1) + (10) * (p 2) + (10) * (p 3) + (10) * (p 4)), ((27) * (p 0) + (-135/13) * (p 1) + (-135/13) * (p 2) + (-81/13) * (p 3) + (-189/13) * (p 4)), ((-576/91) * (p 1) + (360/91) * (p 2) + (216/91) * (p 3) + (72/13) * (p 4)), ((54/7) * (p 1) + (-54/7) * (p 2)), ((36/7) * (p 2) + (-36/7) * (p 3))], ?_, ?_, ?_⟩
      · intro i
        fin_cases i <;> first | exact hn0 | exact hn1 | exact hn2 | exact hn3 | exact hn4
      · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_succ, Matrix.cons_val_zero, add_zero]
        linarith
      · intro i
        fin_cases i <;> norm_num [Fin.sum_univ_succ, masses, Matrix.cons_val_succ, Matrix.cons_val_zero] <;> ring
    ·
      by_cases cut2 : (1/9) * (p 3-p 4) ≤ 5/18 - p 0 + (13/18) * (p 0-p 1) + (4/9) * (p 1-p 2)
      ·
        have hn0 : 0 ≤ ((-26) * (p 0) + (10) * (p 1) + (10) * (p 2) + (10) * (p 3) + (10) * (p 4)) := by linarith
        have hn1 : 0 ≤ ((27) * (p 0) + (-27) * (p 1)) := by linarith
        have hn2 : 0 ≤ ((18) * (p 1) + (-45/4) * (p 2) + (-27/4) * (p 3) + (-63/4) * (p 4)) := by linarith
        have hn3 : 0 ≤ ((-81/28) * (p 2) + (81/28) * (p 3) + (27/4) * (p 4)) := by linarith
        have hn4 : 0 ≤ ((36/7) * (p 2) + (-36/7) * (p 3)) := by linarith
        refine ⟨5, ![((-26) * (p 0) + (10) * (p 1) + (10) * (p 2) + (10) * (p 3) + (10) * (p 4)), ((27) * (p 0) + (-27) * (p 1)), ((18) * (p 1) + (-45/4) * (p 2) + (-27/4) * (p 3) + (-63/4) * (p 4)), ((-81/28) * (p 2) + (81/28) * (p 3) + (27/4) * (p 4)), ((36/7) * (p 2) + (-36/7) * (p 3))], ?_, ?_, ?_⟩
        · intro i
          fin_cases i <;> first | exact hn0 | exact hn1 | exact hn2 | exact hn3 | exact hn4
        · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_succ, Matrix.cons_val_zero, add_zero]
          linarith
        · intro i
          fin_cases i <;> norm_num [Fin.sum_univ_succ, masses, Matrix.cons_val_succ, Matrix.cons_val_zero] <;> ring
      ·
        have hn0 : 0 ≤ ((-26) * (p 0) + (10) * (p 1) + (10) * (p 2) + (10) * (p 3) + (10) * (p 4)) := by linarith
        have hn1 : 0 ≤ ((27) * (p 0) + (-27) * (p 1)) := by linarith
        have hn2 : 0 ≤ ((18) * (p 1) + (-18) * (p 2)) := by linarith
        have hn3 : 0 ≤ ((9) * (p 2) + (-9) * (p 3) + (-21) * (p 4)) := by linarith
        have hn4 : 0 ≤ ((12) * (p 4)) := by linarith
        refine ⟨6, ![((-26) * (p 0) + (10) * (p 1) + (10) * (p 2) + (10) * (p 3) + (10) * (p 4)), ((27) * (p 0) + (-27) * (p 1)), ((18) * (p 1) + (-18) * (p 2)), ((9) * (p 2) + (-9) * (p 3) + (-21) * (p 4)), ((12) * (p 4))], ?_, ?_, ?_⟩
        · intro i
          fin_cases i <;> first | exact hn0 | exact hn1 | exact hn2 | exact hn3 | exact hn4
        · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_succ, Matrix.cons_val_zero, add_zero]
          linarith
        · intro i
          fin_cases i <;> norm_num [Fin.sum_univ_succ, masses, Matrix.cons_val_succ, Matrix.cons_val_zero] <;> ring

#print axioms balanced_cover
end MeanSelection43
