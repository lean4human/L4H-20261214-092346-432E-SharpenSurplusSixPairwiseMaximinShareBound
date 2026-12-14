import PMMSStructure
import PMMSBaseCertificate

open Finset

def pmmsRepresentative {k : ℕ} (d : LiftAgent k) (i : Fin 3) : LiftAgent k :=
  if i = 1 then d else .inl i

theorem pmmsRepresentative_row {k : ℕ} {d : LiftAgent k} (hd : liftRow d = 1) (i : Fin 3) :
    liftRow (pmmsRepresentative d i) = i := by
  by_cases h : i = 1
  · subst i
    simpa [pmmsRepresentative] using hd
  · simp [pmmsRepresentative, h, liftRow]

theorem pmmsRepresentative_injective {k : ℕ} {d : LiftAgent k} (hd : liftRow d = 1) :
    Function.Injective (pmmsRepresentative d) := by
  intro i j h
  simpa [pmmsRepresentative_row hd] using congrArg liftRow h

theorem pmmsRepresentative_free {k : ℕ} (a : LiftGood k → LiftAgent k) (d : LiftAgent k)
    (h : liftFree a = insert d liftSmall) (i : Fin 3) :
    pmmsRepresentative d i ∈ liftFree a := by
  rw [h]
  fin_cases i <;> simp [pmmsRepresentative, liftSmall]

theorem liftUpper {k : ℕ} (a : LiftGood k → LiftAgent k) : LiftBlocked a := by
  classical
  by_contra unblocked
  obtain ⟨d, drow, free⟩ := liftCore_exists a unblocked
  let rep := pmmsRepresentative d
  have inj : Function.Injective rep := pmmsRepresentative_injective drow
  have rrow (i : Fin 3) : liftRow (rep i) = i := pmmsRepresentative_row drow i
  have rfree (i : Fin 3) : rep i ∈ liftFree a := pmmsRepresentative_free a d free i
  have rmem (i : LiftAgent k) (hi : i ∈ liftFree a) : ∃ j, rep j = i := by
    rw [free, mem_insert] at hi
    rcases hi with rfl | hi
    · exact ⟨1, by simp [rep, pmmsRepresentative]⟩
    · simp [liftSmall] at hi
      rcases hi with rfl | rfl
      · exact ⟨0, by simp [rep, pmmsRepresentative]⟩
      · exact ⟨2, by simp [rep, pmmsRepresentative]⟩
  let old (i : Fin 3) := liftOldPart (liftBundle a (rep i))
  have rowValue (i : Fin 3) : liftValue (rep i) (liftBundle a (rep i)) = pmmsValue i (old i) := by
    rw [liftFree_value (rfree i), rrow]
  have repOne : rep 1 = d := by simp [rep, pmmsRepresentative]
  by_cases closed : ∀ g : Fin 9, a (Sum.inl g) ∈ liftFree a
  · let b (g : Fin 9) : Fin 3 := Classical.choose (rmem _ (closed g))
    have hba (g : Fin 9) : rep (b g) = a (.inl g) := Classical.choose_spec (rmem _ (closed g))
    have heq (i : Fin 3) : old i = pmmsBundle b i := by
      ext g
      simp only [old, mem_liftOldPart, mem_liftBundle, pmmsBundle, mem_filter, mem_univ, true_and]
      rw [← hba]
      exact inj.eq_iff
    obtain ⟨i,j,s,t,hij,hdt,hs,ht,hp,hbound⟩ := pmmsBaseUpper b
    have side (w : Finset (Fin 9)) (hw : w ⊆ pmmsBundle b i ∪ pmmsBundle b j) :
        liftOldSet w ⊆ liftPool a (rep i) (rep j) := by
      intro g hg
      cases g with
      | inr g => exact False.elim (inr_notMem_liftOldSet _ _ hg)
      | inl g =>
        have h := mem_union.mp (hw (inl_mem_liftOldSet _ _ |>.mp hg))
        simp only [← heq, old, mem_liftOldPart] at h
        exact mem_union.mpr h
    have hd : Disjoint (liftOldSet s : Finset (LiftGood k)) (liftOldSet t) := by
      rw [Finset.disjoint_left]
      intro g hgs hgt
      cases g with
      | inr g => exact inr_notMem_liftOldSet _ _ hgs
      | inl g =>
        exact Finset.disjoint_left.mp hdt ((inl_mem_liftOldSet _ _).mp hgs)
          ((inl_mem_liftOldSet _ _).mp hgt)
    apply unblocked
    apply liftBlock_of_parts (inj.ne hij) hd (side s hs) (side t ht)
    · simpa only [liftOldSet_value, rrow] using hp
    · simpa only [liftOldSet_value, rrow, rowValue, heq] using hbound
  · push Not at closed
    obtain ⟨g, hg⟩ := closed
    let j := a (.inl g)
    have hgj : ∃ f : Fin k, a (.inr f) = j := by
      simpa [mem_liftFree, j] using hg
    obtain ⟨f, hf⟩ := hgj
    have hgd : g ∉ old 1 := by
      intro h
      have he : a (.inl g) = rep 1 := mem_liftBundle.mp ((mem_liftOldPart _ _).mp h)
      exact hg (he.symm ▸ rfree 1)
    have hv : pmmsValue 1 (old 1) < 1100000000000000000 :=
      (sum_le_sum_of_subset (subset_univ _)).trans_lt (pmmsRowTotal 1)
    have hw := pmmsRowOneMinimum g
    have h : 219458684395913 * pmmsValue 1 (old 1) ≤ 16686127597476857 * pmmsWeights 1 g := by omega
    have hdj : rep 1 ≠ j := by
      intro h
      apply hg
      change j ∈ liftFree a
      rw [← h]
      exact rfree 1
    have hr : liftValue (rep 1) {Sum.inr f} = 2000000000000000000 := by
      simp [liftValue, liftWeights, rrow]
    have hval : liftWeights (rep 1) (.inl g) = pmmsWeights 1 g := by
      simp [liftWeights, rrow]
    have hs : ({Sum.inr f} : Finset (LiftGood k)) ⊆ liftPool a (rep 1) j :=
      singleton_subset_iff.mpr (mem_union_right _ (mem_liftBundle.mpr hf))
    have hgOwn : Sum.inl g ∉ liftBundle a (rep 1) := fun hgown =>
      hgd ((mem_liftOldPart _ _).mpr hgown)
    have ht : insert (Sum.inl g) (liftBundle a (rep 1)) ⊆ liftPool a (rep 1) j := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_union_right _ (mem_liftBundle.mpr rfl)
      · exact mem_union_left _ hx
    have hd : Disjoint ({Sum.inr f} : Finset (LiftGood k))
        (insert (Sum.inl g) (liftBundle a (rep 1))) := by
      simp [Finset.disjoint_singleton_left, mem_liftFree.mp (rfree 1) f]
    have hown : liftValue (rep 1) (liftBundle a (rep 1)) < 1100000000000000000 := by
      rw [rowValue]
      exact (sum_le_sum_of_subset (subset_univ _)).trans_lt (pmmsRowTotal 1)
    have hsum : liftValue (rep 1) (insert (Sum.inl g) (liftBundle a (rep 1))) =
        pmmsWeights 1 g + pmmsValue 1 (old 1) := by
      rw [show liftValue (rep 1) (insert (Sum.inl g) (liftBundle a (rep 1))) =
          liftWeights (rep 1) (.inl g) + liftValue (rep 1) (liftBundle a (rep 1)) by
        simp [liftValue, sum_insert hgOwn], hval, rowValue]
    have hweight := pmmsWeights_pos 1 g
    apply unblocked
    apply liftBlock_of_parts hdj hd hs ht
    · rw [hr, hsum, lt_min_iff]
      omega
    · rw [hr, hsum, rowValue]
      rw [rowValue] at hown
      omega
