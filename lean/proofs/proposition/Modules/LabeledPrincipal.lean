import PrincipalPermanent
import LabelFactors

open scoped BigOperators

namespace ThreeBlockPermanent

private def label (n : ℕ) : Fin n ↪ ℕ :=
  ⟨fun i => i.val+1, fun i j h => Fin.ext (by change i.val+1 = j.val+1 at h; omega)⟩

private theorem label_univ (n : ℕ) : (Finset.univ : Finset (Fin n)).map (label n) = Finset.Icc 1 n := by
  ext i
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Icc]
  constructor
  · rintro ⟨j,rfl⟩
    have := j.isLt
    change 1 ≤ j.val+1 ∧ j.val+1 ≤ n
    omega
  · intro h
    exact ⟨⟨i-1, by omega⟩, by change i-1+1=i; omega⟩

private theorem label_filter (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun i => p (label n i))).map (label n) =
      (Finset.Icc 1 n).filter p := by
  rw [← label_univ n]
  ext j
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, rfl⟩, hi⟩
  · rintro ⟨⟨i,rfl⟩, hi⟩
    exact ⟨i, hi, rfl⟩

def labelBound {n : ℕ} (hn : 0 < n) (b : Fin n → Fin n) (i : ℕ) : ℕ :=
  (b ⟨min (i-1) (n-1), by have := min_le_right (i-1) (n-1); omega⟩).val + 1

theorem labelBound_mono {n : ℕ} {hn : 0 < n} {b : Fin n → Fin n} (hb : Monotone b) :
    Monotone (labelBound hn b) := by
  intro i j h
  unfold labelBound
  apply Nat.succ_le_succ
  apply hb
  change min (i-1) (n-1) ≤ min (j-1) (n-1)
  exact min_le_min_right _ (Nat.sub_le_sub_right h 1)

theorem labelBound_le {n : ℕ} (hn : 0 < n) (b : Fin n → Fin n) (i : ℕ) :
    labelBound hn b i ≤ n := by
  unfold labelBound
  have := (b ⟨min (i-1) (n-1), by have := min_le_right (i-1) (n-1); omega⟩).isLt
  omega

private theorem labelBound_label {n : ℕ} (hn : 0 < n) (b : Fin n → Fin n) (i : Fin n) :
    labelBound hn b (label n i) = label n (b i) := by
  unfold labelBound
  have heq : (⟨min (label n i - 1) (n-1), by
      have := min_le_right (label n i - 1) (n-1); omega⟩ : Fin n) = i := by
    apply Fin.ext
    change min (i.val+1-1) (n-1) = i.val
    have := i.isLt
    omega
  rw [heq]
  rfl

theorem principal_labeled {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → Fin n) (hb : Monotone b) (hdiag : ∀ i, i ≤ b i)
    (hA : ∀ i j, A i j = if j ≤ b i then 1 else 0)
    (p : ℕ → Prop) [DecidablePred p] :
    let S := Finset.univ.filter fun i : Fin n => p (i.val+1)
    (A.submatrix (fun i : S => i.val) (fun i : S => i.val)).permanent =
      ∏ i ∈ (Finset.Icc 1 n).filter p,
        (((((Finset.Icc 1 n).filter p).filter (fun j => i < j ∧ j ≤ labelBound hn b i)).card : ℝ) + 1) := by
  dsimp
  let S := Finset.univ.filter fun i : Fin n => p (label n i)
  let T := (Finset.Icc 1 n).filter p
  change (A.submatrix (fun i : S => i.val) (fun i : S => i.val)).permanent =
    ∏ i ∈ T, (((T.filter (fun j => i < j ∧ j ≤ labelBound hn b i)).card : ℝ) + 1)
  rw [principal_perm A b hb hdiag hA S]
  have ht : S.map (label n) = T := label_filter n p
  rw [← ht, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro i _
  rw [labelBound_label]
  rw [Finset.filter_map, Finset.card_map]
  congr
  funext j
  apply propext
  change (i < j ∧ j ≤ b i) ↔ (i.val+1 < j.val+1 ∧ j.val+1 ≤ (b i).val+1)
  change (i.val < j.val ∧ j.val ≤ (b i).val) ↔ _
  omega

theorem principal_interval {n a z : ℕ} (ha : 1 ≤ a) (hz : z ≤ n) (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → Fin n)
    (hb : Monotone b) (hdiag : ∀ i, i ≤ b i)
    (hA : ∀ i j, A i j = if j ≤ b i then 1 else 0) :
    let S := Finset.univ.filter fun i : Fin n => a ≤ i.val+1 ∧ i.val+1 ≤ z
    (A.submatrix (fun i : S => i.val) (fun i : S => i.val)).permanent =
      ∏ i ∈ Finset.Icc a z, ((intervalWidth (labelBound hn b) z i : ℝ) + 1) := by
  dsimp
  rw [principal_labeled hn A b hb hdiag hA (fun i => a ≤ i ∧ i ≤ z)]
  have heq : (Finset.Icc 1 n).filter (fun i => a ≤ i ∧ i ≤ z) = Finset.Icc a z := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [heq]
  apply Finset.prod_congr rfl
  intro i hi
  rw [interval_count hi, intervalWidth]

theorem principal_residue {n : ℕ} (hn : 0 < n) (r : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → Fin n)
    (hb : Monotone b) (hdiag : ∀ i, i ≤ b i)
    (hA : ∀ i j, A i j = if j ≤ b i then 1 else 0) :
    let S := Finset.univ.filter fun i : Fin n => (i.val+1)%3 = r
    (A.submatrix (fun i : S => i.val) (fun i : S => i.val)).permanent =
      ∏ i ∈ residueRows n r, ((residueWidth (labelBound hn b) i : ℝ) + 1) := by
  dsimp
  rw [principal_labeled hn A b hb hdiag hA (fun i => i%3 = r)]
  apply Finset.prod_congr rfl
  intro i hi
  change (((residueRows n r).filter (fun j => i < j ∧ j ≤ labelBound hn b i)).card : ℝ) + 1 =
    (residueWidth (labelBound hn b) i : ℝ) + 1
  rw [residue_count hi (labelBound_le hn b i), residueWidth]

end ThreeBlockPermanent
