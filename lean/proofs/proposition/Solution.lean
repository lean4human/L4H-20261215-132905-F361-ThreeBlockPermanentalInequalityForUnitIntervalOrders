import Target
import LabeledPrincipal

open ThreeBlockPermanent

theorem wishpool_solution : wishpool_target_prop := by
  intro n h₁ h₂ A b hb hdiag hA h₁pos hcuts h₂le
  dsimp
  have hn : 0 < n := by omega
  rw [principal_residue hn 0 A b hb hdiag hA,
    principal_residue hn 1 A b hb hdiag hA,
    principal_residue hn 2 A b hb hdiag hA,
    principal_interval (a := 1) (z := h₁) le_rfl (by omega) hn A b hb hdiag hA,
    principal_interval h₁pos h₂le hn A b hb hdiag hA,
    principal_interval (a := h₂) (z := n) (by omega) le_rfl hn A b hb hdiag hA,
    residue_prod, block_prod n h₁ h₂ _ h₁pos hcuts h₂le]
  exact block_product_bound n h₁ h₂ _ hcuts (labelBound_mono hb) (labelBound_le hn b)
