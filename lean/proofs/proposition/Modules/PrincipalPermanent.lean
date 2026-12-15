import FerrersPermanent

open scoped BigOperators

namespace ThreeBlockPermanent

private theorem permanent_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (M : Matrix ι ι ℝ) :
    (M.submatrix e e).permanent = M.permanent := by
  unfold Matrix.permanent
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ (fun σ => ?_)
  refine Fintype.prod_equiv e _ _ (fun j => ?_)
  simp [Matrix.submatrix_apply, Equiv.permCongr_apply]

private theorem prefix_card {m : ℕ} (p : Fin m → Prop) [DecidablePred p]
    (hp : ∀ i j, i ≤ j → p j → p i) (j : Fin m) :
    p j ↔ j.val < (Finset.univ.filter p).card := by
  constructor
  · intro h
    have hsub : Finset.Iic j ⊆ Finset.univ.filter p :=
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp _ _ (Finset.mem_Iic.mp hi) h⟩
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    omega
  · intro h
    by_contra hn
    have hsub : Finset.univ.filter p ⊆ Finset.Iio j := by
      intro i hi
      exact Finset.mem_Iio.mpr (lt_of_not_ge (fun hle => hn (hp _ _ hle (Finset.mem_filter.mp hi).2)))
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    omega

theorem principal_perm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → Fin n)
    (hb : Monotone b) (hdiag : ∀ i, i ≤ b i)
    (hA : ∀ i j, A i j = if j ≤ b i then 1 else 0) (S : Finset (Fin n)) :
    (A.submatrix (fun i : S => i.val) (fun i : S => i.val)).permanent =
      ∏ i ∈ S, (((S.filter fun j => i < j ∧ j ≤ b i).card : ℝ) + 1) := by
  classical
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let pos (i : Fin S.card) : Fin n := (e i).val
  have hpos : StrictMono pos := fun _ _ h => e.strictMono h
  let allowed (i j : Fin S.card) : Prop := pos j ≤ b (pos i)
  let cnt (i : Fin S.card) : ℕ := (Finset.univ.filter (allowed i)).card
  have hprefix (i j : Fin S.card) : allowed i j ↔ j.val < cnt i :=
    prefix_card (allowed i) (fun k l h h' => (hpos.monotone h).trans h') j
  have hself (i : Fin S.card) : i.val < cnt i := (hprefix i i).mp (hdiag (pos i))
  have hcnt (i : Fin S.card) : cnt i ≤ S.card := by
    simpa [cnt] using Finset.card_filter_le (Finset.univ : Finset (Fin S.card)) (allowed i)
  have hcnt_mono : Monotone cnt := by
    intro i j hij
    apply Finset.card_le_card
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact (show pos k ≤ b (pos i) from hk).trans (hb (hpos.monotone hij))
  let c (i : Fin S.card) := cnt i - 1
  have hc : Monotone c := fun _ _ h => Nat.sub_le_sub_right (hcnt_mono h) _
  have hci (i : Fin S.card) : i.val ≤ c i := by have := hself i; dsimp [c]; omega
  have hcn (i : Fin S.card) : c i < S.card := by
    have := hself i
    have := hcnt i
    dsimp [c]
    omega
  let sub : Matrix S S ℝ := A.submatrix Subtype.val Subtype.val
  have hmat : sub.submatrix e.toEquiv e.toEquiv = ferrers c := by
    ext i j
    change A (pos i) (pos j) = _
    rw [hA]
    unfold ferrers
    have hr : j ≤ (⟨c i, hcn i⟩ : Fin S.card) ↔ allowed i j := by
      change j.val ≤ c i ↔ allowed i j
      rw [hprefix]
      have := hself i
      dsimp [c]
      omega
    exact if_congr hr.symm rfl rfl
  change sub.permanent = _
  rw [← permanent_reindex e.toEquiv sub, hmat, ferrers_perm c hc hci hcn]
  have hcard (i : Fin S.card) :
      c i = i.val + (S.filter fun j => pos i < j ∧ j ≤ b (pos i)).card := by
    let fs : Finset (Fin S.card) := Finset.univ.filter (allowed i)
    have hparts := Finset.card_filter_add_card_filter_not (s := fs) (fun j => j ≤ i)
    have hleft : fs.filter (fun j => j ≤ i) = Finset.Iic i := by
      ext j
      simp only [fs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
      exact ⟨And.right, fun h => ⟨(hpos.monotone h).trans (hdiag _), h⟩⟩
    have hright : (fs.filter fun j => ¬j ≤ i).card =
        (S.filter fun j => pos i < j ∧ j ≤ b (pos i)).card := by
      apply Finset.card_bij (fun j _ => pos j)
      · intro j hj
        simp only [fs, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
        exact Finset.mem_filter.mpr ⟨(e j).property, hpos hj.2, hj.1⟩
      · exact fun _ _ _ _ h => hpos.injective h
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hj, hij, hjb⟩
        let k := e.symm ⟨j, hj⟩
        have hk : pos k = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
        refine ⟨k, ?_, hk⟩
        simp only [fs, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        refine ⟨?_, hpos.lt_iff_lt.mp (by rwa [hk])⟩
        change pos k ≤ b (pos i)
        rwa [hk]
    rw [hleft, hright, Fin.card_Iic] at hparts
    change _ = cnt i at hparts
    dsimp [c]
    omega
  let f (i : Fin n) : ℝ := (((S.filter fun j => i < j ∧ j ≤ b i).card : ℕ) : ℝ) + 1
  calc
    _ = ∏ i : Fin S.card, f (pos i) := by
      apply Finset.prod_congr rfl
      intro i _
      have h := hcard i
      have h' : (c i : ℝ) = i.val + ((S.filter fun j => pos i < j ∧ j ≤ b (pos i)).card : ℕ) := by
        exact_mod_cast h
      rw [h']
      dsimp [f]
      ring
    _ = ∏ i : S, f i.val := e.toEquiv.prod_comp (fun i : S => f i.val)
    _ = _ := (Finset.prod_subtype S (fun _ => Iff.rfl) f).symm

end ThreeBlockPermanent
