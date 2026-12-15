import Mathlib

open scoped BigOperators

namespace ThreeBlockPermanent

private noncomputable def ratio (t : ℕ) : ℝ := ((t : ℝ) + 2) / ((t : ℝ) + 1)

private theorem one_le_ratio (t : ℕ) : 1 ≤ ratio t := by
  unfold ratio
  rw [le_div_iff₀ (by positivity)]
  linarith

private theorem telescope (a m : ℕ) :
    (∏ t ∈ Finset.range m, if t < a then ratio t else 1) = ((min a m : ℕ) : ℝ) + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    by_cases h : m < a
    · have hnext : m + 1 ≤ a := by omega
      rw [ite_eq_left h, min_eq_right h.le, min_eq_right hnext]
      push_cast
      unfold ratio
      have hn : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    · have ha : a ≤ m := by omega
      rw [ite_eq_right h, min_eq_left ha, min_eq_left (by omega), mul_one]

private theorem product_telescope {ι : Type*} (s : Finset ι) (v : ι → ℕ) (m : ℕ)
    (hb : ∀ i ∈ s, v i ≤ m) :
    (∏ i ∈ s, ((v i : ℝ) + 1)) =
      ∏ t ∈ Finset.range m, ratio t ^ (s.filter fun i => t < v i).card := by
  calc
    _ = ∏ i ∈ s, ∏ t ∈ Finset.range m, if t < v i then ratio t else 1 := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [telescope, min_eq_left (hb i hi)]
    _ = ∏ t ∈ Finset.range m, ∏ i ∈ s, if t < v i then ratio t else 1 := by
      exact Finset.prod_comm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro t ht
      rw [← Finset.prod_filter]
      simp

theorem product_le_of_thresholds {ι κ : Type*} (s : Finset ι) (u : Finset κ)
    (v : ι → ℕ) (w : κ → ℕ) (m : ℕ)
    (hbv : ∀ i ∈ s, v i ≤ m) (hbw : ∀ i ∈ u, w i ≤ m)
    (hc : ∀ t < m, (s.filter fun i => t < v i).card ≤ (u.filter fun i => t < w i).card) :
    (∏ i ∈ s, ((v i : ℝ) + 1)) ≤ (∏ i ∈ u, ((w i : ℝ) + 1)) := by
  rw [product_telescope s v m hbv, product_telescope u w m hbw]
  apply Finset.prod_le_prod₀
  · intro t _
    exact pow_nonneg (by linarith [one_le_ratio t]) _
  · intro t ht
    exact pow_le_pow_right₀ (one_le_ratio t) (hc t (Finset.mem_range.mp ht))

end ThreeBlockPermanent
