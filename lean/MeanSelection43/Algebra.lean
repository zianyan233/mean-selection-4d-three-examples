import Mathlib

namespace MeanSelection43
noncomputable section

def r : ℝ := Real.sqrt 13
def sharp : ℝ := (11-r)/4
def aStar : ℝ := (35-2*r)/69
def sStar : ℝ := (19-5*r)/8

theorem r_sq : r^2 = 13 := by
  unfold r
  exact Real.sq_sqrt (by norm_num)

theorem r_range : 18/5 < r ∧ r < 91/25 := by
  have h := r_sq
  have hn : 0 ≤ r := Real.sqrt_nonneg _
  constructor <;> nlinarith

theorem sharp_gt : (46/25 : ℝ) < sharp := by
  unfold sharp
  linarith [r_range.2]

theorem square_identity (a : ℝ) :
    sStar*(1-a)*(9-17*a)-2*(4-9*a)*(3*a-1) =
      (17*sStar+54)*(a-aStar)^2 := by
  unfold sStar aStar
  linear_combination
    (85*a/138 + 85*r/9522 - 1865/4761) * r_sq

theorem anchor_mixed (x y : ℝ) :
    (1/4:ℝ)*(2*x)^2+(3/4)*(x+y)^2
      -(4/5)*((5/4)*x+(3/4)*y)^2
      -(2/5)*((5/4)*x^2+(3/4)*y^2) = 0 := by ring

theorem anchor_repeated (x : ℝ) :
    (2*x)^2-(4/5)*(2*x)^2-(2/5)*(2*x^2) = 0 := by ring

def cost (a k : ℝ) := (k-3*a)^2+(3-6*a)*(3-k)*(k+1)

theorem lower_envelope (a : ℝ) (ha : 1/3 ≤ a) :
    cost a 1 = cost a 2 ∧ cost a 1 ≤ cost a 0 ∧ cost a 1 ≤ cost a 3 := by
  unfold cost
  refine ⟨by ring, ?_, ?_⟩ <;> nlinarith

theorem lower_at_star :
    cost aStar 1 = sharp*((1-aStar)*(9-17*aStar)) := by
  have hh := square_identity aStar
  have h : (9+2*sStar)/5 = sharp := by unfold sStar sharp; ring
  simp only [sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] at hh
  unfold cost
  linear_combination (-2/5)*hh + ((1-aStar)*(9-17*aStar))*h

open scoped BigOperators

theorem moderate_jensen (a : ℝ) (b : Fin 4 → ℝ)
    (hb : ∀ i, b i < 1/6) (hs : ∑ i, b i = 1-a)
    (ha : 1/3 < a) :
    2*(1-a) ≤ (3*a-1)*(∑ i, b i / (1-6*b i)) := by
  have hg (i : Fin 4) : 0 < 1 - 6 * b i := by linarith [hb i]
  have hden : (∑ i, (1-6*b i)) = 6*a-2 := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
    norm_num
    ring
  have H := Finset.sq_sum_div_le_sum_sq_div (R := ℝ) Finset.univ
    (fun (_ : Fin 4) => 1) (g := fun i => 1-6*b i) (fun i _ => hg i)
  have hex : (∑ _ : Fin 4, (1 : ℝ)) ^ 2 = 16 := by norm_num
  have H' : 16/(6*a-2) ≤ ∑ i, 1/(1-6*b i) := by
    simpa only [hex, hden, one_pow] using H
  have hmul := (div_le_iff₀ (show 0 < 6*a-2 by linarith)).mp H'
  have hh (i : Fin 4) : 1/(1-6*b i) = 1 + 6*(b i/(1-6*b i)) := by
    field_simp [(hg i).ne']
    <;> ring
  simp_rw [hh] at hmul
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hmul
  norm_num at hmul
  nlinarith

theorem moderate_cap (a S s : ℝ) (ha : 1/3 ≤ a) (ha' : a ≤ 4/9)
    (hS : 0 ≤ S) (hJ : 2*(1-a) ≤ (3*a-1)*S)
    (hdef : s * ((5/2-5*a)*S + (1-a)/2) = 4-9*a) :
    0 ≤ s ∧ s ≤ sStar ∧ s*S ≤ 6/5 := by
  have hpos : 0 < 5/2-5*a := by linarith
  have hden : 0 < (5/2-5*a)*S+(1-a)/2 := by
    have := mul_nonneg hpos.le hS
    linarith
  have hs : 0 ≤ s := by
    apply nonneg_of_mul_nonneg_left _ hden
    rw [hdef]
    linarith
  have hJ' := mul_le_mul_of_nonneg_left hJ hpos.le
  have h1 : (1-a)*(9-17*a) ≤
      2*((5/2-5*a)*S + (1-a)/2)*(3*a-1) := by nlinarith [hJ']
  have hV : 0 < (1-a)*(9-17*a) := mul_pos (by linarith) (by linarith)
  have h2 := mul_le_mul_of_nonneg_left h1 hs
  have h3 : s*((1-a)*(9-17*a)) ≤ 2*(4-9*a)*(3*a-1) := by
    calc
      _ ≤ s*(2*((5/2-5*a)*S + (1-a)/2)*(3*a-1)) := h2
      _ = _ := by linear_combination (2*(3*a-1))*hdef
  have hcoef : 0 ≤ 17*sStar+54 := by unfold sStar; linarith [r_range.2]
  have h4 : 2*(4-9*a)*(3*a-1) ≤ sStar*((1-a)*(9-17*a)) := by
    have h := mul_nonneg hcoef (sq_nonneg (a-aStar))
    rw [← square_identity] at h
    nlinarith
  refine ⟨hs, le_of_mul_le_mul_right (h3.trans h4) hV, ?_⟩
  have hb : s*S*(5/2-5*a) ≤ (6/5)*(5/2-5*a) := by
    have h5 := mul_nonneg hs (show 0 ≤ (1-a)/2 by linarith)
    nlinarith
  exact le_of_mul_le_mul_right hb hpos

theorem moderate_normalization (N W desired : ℝ)
    (he : desired = 4-3*W)
    (hs : 9*N-9 = (4*N-3*W)-desired) :
    N = 1 := by linarith

theorem moderate_light_moments (a b B zi Z zh C s : ℝ)
    (hm : a+B=1) (hz : Z+zh+s=2*C) (hr : (1-6*b)*zi=s*b) :
    let row := b*Z+(B-2*b)*zi
    let v := (a-2*b)*zi+(zh-C)*b
    row+v=C*b+2*b*zi ∧ row+2*v=a*zi+b*zh := by
  dsimp
  constructor <;> linear_combination zi*hm + b*hz + hr

theorem moderate_heavy_moment (a B S s : ℝ)
    (hm : B=1-a) (hdef : s*((5/2-5*a)*S+(1-a)/2)=4-9*a) :
    4-3*s*((B-1/6)*S+B/6)=a*(9-2*s*S) := by
  linear_combination -hdef + (-3*s*S-s/2)*hm

#print axioms moderate_light_moments
#print axioms moderate_heavy_moment
#print axioms moderate_jensen
#print axioms moderate_cap
#print axioms moderate_normalization
#print axioms square_identity
#print axioms lower_at_star
#print axioms anchor_mixed
end
end MeanSelection43
