import BlockFactors

open scoped BigOperators

namespace ThreeBlockPermanent

theorem interval_count {a z i k : ℕ} (hi : i ∈ Finset.Icc a z) :
    ((Finset.Icc a z).filter fun j => i < j ∧ j ≤ k).card = min k z - i := by
  have hi' := Finset.mem_Icc.mp hi
  have heq : (Finset.Icc a z).filter (fun j => i < j ∧ j ≤ k) =
      Finset.Icc (i+1) (min k z) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
    omega
  rw [heq, Nat.card_Icc]
  omega

def residueRows (n r : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter fun i => i % 3 = r

theorem residue_count {n r i k : ℕ} (hi : i ∈ residueRows n r) (hk : k ≤ n) :
    ((residueRows n r).filter fun j => i < j ∧ j ≤ k).card = (k - i) / 3 := by
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
  have hir := (Finset.mem_filter.mp hi).2
  have hc : (Finset.Icc 1 ((k-i)/3)).card =
      ((residueRows n r).filter fun j => i < j ∧ j ≤ k).card := by
    apply Finset.card_bij (fun d _ => i+3*d)
    · intro d hd
      obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hd
      simp only [residueRows, Finset.mem_filter, Finset.mem_Icc]
      omega
    · intro d _ e _ h
      omega
    · intro j hj
      simp only [residueRows, Finset.mem_filter, Finset.mem_Icc] at hj
      have hdiv : (j-i) % 3 = 0 := by omega
      refine ⟨(j-i)/3, Finset.mem_Icc.mpr ⟨by omega,by omega⟩, by omega⟩
  rw [Nat.card_Icc] at hc
  omega

theorem residue_prod (n : ℕ) (b : ℕ → ℕ) :
    (∏ i ∈ residueRows n 0, ((residueWidth b i : ℝ) + 1)) *
      (∏ i ∈ residueRows n 1, ((residueWidth b i : ℝ) + 1)) *
      (∏ i ∈ residueRows n 2, ((residueWidth b i : ℝ) + 1)) =
      ∏ i ∈ Finset.Icc 1 n, ((residueWidth b i : ℝ) + 1) := by
  simp only [residueRows, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  split_ifs <;> simp_all
  omega

private theorem interval_filter {n a z : ℕ} (ha : 1 ≤ a) (hz : z ≤ n) :
    Finset.Icc a z = (Finset.Icc 1 n).filter (fun i => a ≤ i ∧ i ≤ z) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

def intervalWidth (b : ℕ → ℕ) (z i : ℕ) : ℕ := min (b i) z - i

theorem block_prod (n c₁ c₂ : ℕ) (b : ℕ → ℕ)
    (hc₁ : 1 ≤ c₁) (hcuts : c₁ < c₂) (hc₂ : c₂ ≤ n) :
    (∏ i ∈ Finset.Icc 1 c₁, ((intervalWidth b c₁ i : ℝ) + 1)) *
      (∏ i ∈ Finset.Icc c₁ c₂, ((intervalWidth b c₂ i : ℝ) + 1)) *
      (∏ i ∈ Finset.Icc c₂ n, ((intervalWidth b n i : ℝ) + 1)) =
      ∏ i ∈ Finset.Icc 1 n, ((blockWidth n c₁ c₂ b i : ℝ) + 1) := by
  rw [interval_filter (n := n) (a := 1) le_rfl (by omega : c₁ ≤ n),
    interval_filter (n := n) hc₁ hc₂,
    interval_filter (n := n) (show 1 ≤ c₂ by omega) le_rfl]
  simp only [Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i hi
  obtain ⟨hi₁, hin⟩ := Finset.mem_Icc.mp hi
  rcases lt_trichotomy i c₁ with hlt | rfl | hgt
  · simp [blockWidth, blockEnd, intervalWidth, hlt, hi₁, show i ≤ c₁ by omega,
      show ¬c₁ ≤ i by omega, show ¬c₂ ≤ i by omega]
  · simp [blockWidth, blockEnd, intervalWidth, hc₁, hcuts, hcuts.le,
      show ¬c₂ ≤ i by omega, Nat.sub_eq_zero_of_le (min_le_right (b i) i)]
  · rcases lt_trichotomy i c₂ with hh | rfl | hh
    · simp [blockWidth, blockEnd, intervalWidth, hi₁, hh, hgt.le, hh.le,
        show ¬i ≤ c₁ by omega, show ¬c₂ ≤ i by omega, show ¬i < c₁ by omega]
    · simp [blockWidth, blockEnd, intervalWidth, hc₂, hcuts.le,
        show ¬i ≤ c₁ by omega, show ¬i < c₁ by omega,
        Nat.sub_eq_zero_of_le (min_le_right (b i) i)]
    · simp [blockWidth, blockEnd, intervalWidth, hi₁, hin, hh.le,
        show ¬i ≤ c₁ by omega, show ¬i < c₁ by omega, show ¬i ≤ c₂ by omega, show ¬i < c₂ by omega]

end ThreeBlockPermanent
