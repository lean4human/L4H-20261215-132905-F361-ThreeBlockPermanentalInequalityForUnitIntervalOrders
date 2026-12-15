import Mathlib

namespace ThreeBlockPermanent

private def bandStart (cut gap : ℕ) : ℕ := max 1 (cut + 1 - gap)

private def passCut (cut gap i : ℕ) : ℕ :=
  if i < bandStart cut gap then i else i + (cut - bandStart cut gap)

private theorem passCut_strictMono (cut gap : ℕ) : StrictMono (passCut cut gap) := by
  intro i j hij
  simp only [passCut]
  split_ifs <;> omega

private theorem passCut_bounds {cut gap i : ℕ} (hgap : 0 < gap) :
    i ≤ passCut cut gap i ∧ passCut cut gap i ≤ i + (gap - 1) := by
  have hstart : cut + 1 - gap ≤ bandStart cut gap := le_max_right _ _
  unfold passCut
  split_ifs <;> omega

private theorem passCut_avoids (cut gap i : ℕ) :
    passCut cut gap i < bandStart cut gap ∨ cut ≤ passCut cut gap i := by
  unfold passCut
  split_ifs <;> omega

def shifted (c₁ c₂ gap i : ℕ) : ℕ :=
  passCut c₂ gap (passCut c₁ gap i)

theorem shifted_strictMono (c₁ c₂ gap : ℕ) : StrictMono (shifted c₁ c₂ gap) :=
  (passCut_strictMono c₂ gap).comp (passCut_strictMono c₁ gap)

theorem shifted_row {n c₁ c₂ gap i : ℕ} {b : ℕ → ℕ}
    (hcut : c₁ < c₂) (hgap : 0 < gap) (hi : 1 ≤ i)
    (hb : Monotone b) (hbn : b i ≤ n) (hr : i + 3 * gap ≤ b i) :
    let j := shifted c₁ c₂ gap i
    1 ≤ j ∧ j + gap ≤ b j ∧
      (j + gap ≤ c₁ ∨ c₁ ≤ j ∧ j + gap ≤ c₂ ∨ c₂ ≤ j ∧ j + gap ≤ n) := by
  dsimp
  let k := passCut c₁ gap i
  let j := passCut c₂ gap k
  change 1 ≤ j ∧ j + gap ≤ b j ∧
    (j + gap ≤ c₁ ∨ c₁ ≤ j ∧ j + gap ≤ c₂ ∨ c₂ ≤ j ∧ j + gap ≤ n)
  obtain ⟨hik, hki⟩ := passCut_bounds (cut := c₁) (i := i) hgap
  obtain ⟨hkj, hjk⟩ := passCut_bounds (cut := c₂) (i := k) hgap
  change i ≤ k at hik
  change k ≤ i + (gap - 1) at hki
  change k ≤ j at hkj
  change j ≤ k + (gap - 1) at hjk
  have hmon := hb (hik.trans hkj)
  have hjpos : 1 ≤ j := by omega
  refine ⟨hjpos, by omega, ?_⟩
  have havoid₁ : j < bandStart c₁ gap ∨ c₁ ≤ j := by
    rcases passCut_avoids c₁ gap i with hleft | hright
    · have hstart : bandStart c₁ gap ≤ bandStart c₂ gap := by
        unfold bandStart
        exact max_le_max_left _ (by omega)
      have hjk : j = k := by
        unfold j passCut
        exact ite_eq_left (lt_of_lt_of_le hleft hstart)
      left
      simpa only [hjk] using hleft
    · exact Or.inr (hright.trans hkj)
  have havoid₂ : j < bandStart c₂ gap ∨ c₂ ≤ j := passCut_avoids c₂ gap k
  unfold bandStart at havoid₁ havoid₂
  omega

end ThreeBlockPermanent
