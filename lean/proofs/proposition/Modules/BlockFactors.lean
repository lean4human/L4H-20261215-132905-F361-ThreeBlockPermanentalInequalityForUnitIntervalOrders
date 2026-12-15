import ThresholdInjection
import ThresholdProducts

open scoped BigOperators

namespace ThreeBlockPermanent

def blockEnd (n c₁ c₂ row : ℕ) : ℕ :=
  if row < c₁ then c₁ else if row < c₂ then c₂ else n

def blockWidth (n c₁ c₂ : ℕ) (b : ℕ → ℕ) (row : ℕ) : ℕ :=
  min (b row) (blockEnd n c₁ c₂ row) - row

def residueWidth (b : ℕ → ℕ) (row : ℕ) : ℕ :=
  (b row - row) / 3

theorem block_product_bound (n c₁ c₂ : ℕ) (b : ℕ → ℕ)
    (hcuts : c₁ < c₂) (hb : Monotone b) (hbn : ∀ i, b i ≤ n) :
    (∏ i ∈ Finset.Icc 1 n, ((residueWidth b i : ℝ) + 1)) ≤
      ∏ i ∈ Finset.Icc 1 n, ((blockWidth n c₁ c₂ b i : ℝ) + 1) := by
  apply product_le_of_thresholds _ _ _ _ n
  · intro i _
    unfold residueWidth
    have := hbn i
    omega
  · intro i _
    have hmin : min (b i) (blockEnd n c₁ c₂ i) ≤ b i := min_le_left _ _
    unfold blockWidth
    have := hbn i
    omega
  · intro t _
    apply Finset.card_le_card_of_injOn (shifted c₁ c₂ (t+1))
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hi, ht⟩
      have hi1 := (Finset.mem_Icc.mp hi).1
      have hr : i + 3 * (t+1) ≤ b i := by unfold residueWidth at ht; omega
      let j := shifted c₁ c₂ (t+1) i
      have hj := shifted_row hcuts (by omega : 0 < t+1) hi1 hb (hbn i) hr
      change 1 ≤ j ∧ j + (t+1) ≤ b j ∧
        (j+(t+1) ≤ c₁ ∨ c₁ ≤ j ∧ j+(t+1) ≤ c₂ ∨ c₂ ≤ j ∧ j+(t+1) ≤ n) at hj
      have hjn : j ≤ n := by have := hbn j; omega
      have he : j + (t+1) ≤ blockEnd n c₁ c₂ j := by
        unfold blockEnd
        split_ifs <;> omega
      change j ∈ (Finset.Icc 1 n).filter (fun i => t < blockWidth n c₁ c₂ b i)
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj.1,hjn⟩, ?_⟩
      unfold blockWidth
      have hm : j+(t+1) ≤ min (b j) (blockEnd n c₁ c₂ j) := le_min hj.2.1 he
      omega
    · exact (shifted_strictMono c₁ c₂ (t+1)).injective.injOn

end ThreeBlockPermanent
