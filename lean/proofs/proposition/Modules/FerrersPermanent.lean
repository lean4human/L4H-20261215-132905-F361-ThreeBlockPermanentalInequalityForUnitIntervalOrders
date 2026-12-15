import Mathlib

open scoped BigOperators

namespace ThreeBlockPermanent

noncomputable def ferrers {n : ℕ} (b : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j.val ≤ b i then 1 else 0

private theorem succAbove_le_iff {n : ℕ} (p : Fin (n+1)) (j : Fin n) {k : ℕ}
    (hp : p.val ≤ k) (hk : 0 < k) :
    (p.succAbove j).val ≤ k ↔ j.val ≤ k-1 := by
  by_cases h : j.castSucc < p
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    have hj : j.val < p.val := h
    change j.val ≤ k ↔ j.val ≤ k-1
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    change j.val + 1 ≤ k ↔ j.val ≤ k-1
    omega

private theorem permanent_eq_row_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.permanent = ∑ σ : Equiv.Perm (Fin n), ∏ i, M i (σ i) := by
  rw [← Matrix.permanent_transpose M]
  rfl

theorem ferrers_perm {n : ℕ} (b : Fin n → ℕ) (hb : Monotone b)
    (hi : ∀ i, i.val ≤ b i) (hn : ∀ i, b i < n) :
    (ferrers b).permanent = ∏ i : Fin n, ((b i : ℝ) + 1 - i.val) := by
  induction n with
  | zero => simp [Matrix.permanent_isEmpty]
  | succ n ih =>
    cases n with
    | zero =>
      have hz : b 0 = 0 := by have := hn 0; omega
      have : Subsingleton (Fin 1) := ⟨fun i j => Fin.ext (by have := i.isLt; have := j.isLt; omega)⟩
      rw [Matrix.permanent_eq_elem_of_subsingleton _ 0, Fin.prod_univ_one]
      simp [ferrers, hz]
    | succ n =>
      let c : Fin (n+1) → ℕ := fun i => b i.succ - 1
      have hc : Monotone c := fun i j h => Nat.sub_le_sub_right (hb (Fin.succ_le_succ_iff.mpr h)) 1
      have hci (i : Fin (n+1)) : i.val ≤ c i := by
        have ht := hi i.succ
        change i.val+1 ≤ b i.succ at ht
        dsimp [c]
        omega
      have hcn (i : Fin (n+1)) : c i < n+1 := by
        have ht := hn i.succ
        dsimp [c]
        omega
      have hci' (i : Fin (n+1)) : b i.succ - 1 + 1 = b i.succ := by
        have ht := hi i.succ
        change i.val+1 ≤ b i.succ at ht
        omega
      have hcast (i : Fin (n+1)) : (c i : ℝ) + 1 - i.val = (b i.succ : ℝ) + 1 - i.succ.val := by
        have ht : (c i : ℝ) + 1 = (b i.succ : ℝ) := by
          exact_mod_cast hci' i
        rw [ht]
        simp [Fin.val_succ]
      have hfirst : (∑ p : Fin (n+2), if p.val ≤ b 0 then (1:ℝ) else 0) = (b 0 : ℝ) + 1 := by
        let k : Fin (n+2) := ⟨b 0, hn 0⟩
        change (∑ p : Fin (n+2), if p ≤ k then (1:ℝ) else 0) = _
        rw [← Finset.sum_filter]
        have heq : Finset.univ.filter (fun p : Fin (n+2) => p ≤ k) = Finset.Iic k := by ext p; simp
        rw [heq]
        simp [k, Fin.card_Iic]
      rw [permanent_eq_row_sum]
      let e := Equiv.Perm.decomposeFin' (n := n)
      have hsplit :=
        e.symm.sum_comp (fun σ : Equiv.Perm (Fin (n+2)) =>
          ∏ i : Fin (n+2), ferrers b i (σ i))
      have hsplitRow (p : Fin (n+2)) (σ : Equiv.Perm (Fin (n+1))) :
          (∏ i : Fin (n+2), ferrers b i (e.symm (p,σ) i)) =
            ferrers b 0 p * ∏ i : Fin (n+1), ferrers b i.succ (p.succAbove (σ i)) := by
        rw [Fin.prod_univ_succ]
        simp only [e, Equiv.Perm.decomposeFin'_symm, Equiv.Perm.decomposeFin'Symm_zero,
          Equiv.Perm.decomposeFin'Symm_succ]
      rw [← hsplit, Fintype.sum_prod_type]
      simp only [hsplitRow]
      have hsum : (∑ p : Fin (n+2), ∑ σ : Equiv.Perm (Fin (n+1)),
          ferrers b 0 p * ∏ i, ferrers b i.succ (p.succAbove (σ i))) =
          ∑ p : Fin (n+2), (if p.val ≤ b 0 then (1:ℝ) else 0) * (ferrers c).permanent := by
        apply Finset.sum_congr rfl
        intro p hp
        by_cases hpb : p.val ≤ b 0
        · rw [ite_eq_left hpb, one_mul, permanent_eq_row_sum]
          apply Finset.sum_congr rfl
          intro σ hσ
          simp only [ferrers, hpb, ite_true, one_mul]
          apply Finset.prod_congr rfl
          intro i hidx
          have hbij : b 0 ≤ b i.succ := hb (Fin.zero_le _)
          have hpos : 0 < b i.succ := by
            have h := hi i.succ
            change i.val+1 ≤ b i.succ at h
            omega
          have heq := succAbove_le_iff p (σ i) (hpb.trans hbij) hpos
          exact if_congr heq rfl rfl
        · simp [ferrers, hpb]
      rw [hsum, ← Finset.sum_mul, hfirst, ih c hc hci hcn]
      conv_rhs => rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, Nat.cast_zero, sub_zero]
      congr 1
      exact Finset.prod_congr rfl (fun i _ => hcast i)

end ThreeBlockPermanent
