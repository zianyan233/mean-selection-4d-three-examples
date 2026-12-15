import MeanSelection43.Certificate

namespace MeanSelection43
open scoped BigOperators

def Valid (l : Fin 7) (v : Fin 5) : Prop :=
  (∀ k, 0 ≤ laws l v k) ∧ (∑ k, laws l v k) = 1 ∧
  ∀ i j, (∑ k, laws l v k * (counts k i : ℚ) * (counts k j : ℚ)) =
    (if i = j then (46/25 : ℚ) * masses l v i else 0) +
       masses l v i * offsets l j + offsets l i * masses l v j

instance (l : Fin 7) (v : Fin 5) : Decidable (Valid l v) := by
  unfold Valid
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem vertices_valid (l : Fin 7) (v : Fin 5) : Valid l v := by
  fin_cases l <;> fin_cases v <;> decide +kernel

set_option maxRecDepth 10000 in
theorem counts_total (k : Fin 35) : (∑ i, counts k i) = 3 := by
  fin_cases k <;> decide

#print axioms vertices_valid
#print axioms counts_total
end MeanSelection43
