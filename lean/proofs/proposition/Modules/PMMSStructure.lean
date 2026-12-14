import PMMSLift

open Finset

def liftHolders {k : ℕ} (a : LiftGood k → LiftAgent k) : Finset (LiftAgent k) :=
  (univ : Finset (Fin k)).image (fun g => a (.inr g))

def liftFree {k : ℕ} (a : LiftGood k → LiftAgent k) : Finset (LiftAgent k) :=
  univ \ liftHolders a

theorem mem_liftFree {k : ℕ} {a : LiftGood k → LiftAgent k} {i : LiftAgent k} :
    i ∈ liftFree a ↔ ∀ g : Fin k, a (.inr g) ≠ i := by
  simp [liftFree, liftHolders]

theorem liftFree_card {k : ℕ} (a : LiftGood k → LiftAgent k) :
    3 ≤ (liftFree a).card := by
  have h : (liftHolders a).card ≤ k := by
    unfold liftHolders
    exact Finset.card_image_le.trans_eq (by simp)
  have hsum : (liftFree a).card + (liftHolders a).card = 3 + k := by
    have hcard := card_sdiff_add_card_eq_card (subset_univ (liftHolders a))
    simpa [liftFree] using hcard
  omega

def liftSmall {k : ℕ} : Finset (LiftAgent k) := {.inl 0, .inl 2}

theorem liftSmall_card {k : ℕ} : (liftSmall : Finset (LiftAgent k)).card = 2 := by
  simp [liftSmall, show (0 : Fin 3) ≠ 2 by decide]

theorem liftRow_eq_one {k : ℕ} (i : LiftAgent k) :
    liftRow i = 1 ↔ i ∉ liftSmall := by
  cases i with
  | inl i => fin_cases i <;> simp [liftRow, liftSmall]
  | inr i => simp [liftRow, liftSmall]

def LiftBlocked {k : ℕ} (a : LiftGood k → LiftAgent k) : Prop :=
  ∃ i j : LiftAgent k, ∃ cut : Finset (LiftGood k),
    i ≠ j ∧ 0 < liftCutValue a i j cut ∧
      16905586281872770 * liftValue i (liftBundle a i) ≤ 16686127597476857 * liftCutValue a i j cut

theorem liftFree_value {k : ℕ} {a : LiftGood k → LiftAgent k} {i : LiftAgent k}
    (hi : i ∈ liftFree a) :
    liftValue i (liftBundle a i) = pmmsValue (liftRow i) (liftOldPart (liftBundle a i)) := by
  rw [← liftOldSet_value]
  congr 1
  symm
  exact liftOldSet_eq_of_no_special _ (fun g hg => mem_liftFree.mp hi g (mem_liftBundle.mp hg))

theorem liftTwoBigFree {k : ℕ} {a : LiftGood k → LiftAgent k}
    {i j : LiftAgent k} (hi : i ∈ liftFree a) (hj : j ∈ liftFree a)
    (hirow : liftRow i = 1) (hjrow : liftRow j = 1) (hne : i ≠ j) :
    liftValue i (liftBundle a i) ≤ 550000000000000000 ∨ liftValue j (liftBundle a j) ≤ 550000000000000000 := by
  rw [liftFree_value hi, liftFree_value hj, hirow, hjrow]
  have hd : Disjoint (liftOldPart (liftBundle a i)) (liftOldPart (liftBundle a j)) := by
    rw [Finset.disjoint_left]
    intro g hgi hgj
    exact hne ((mem_liftBundle.mp ((mem_liftOldPart _ _).mp hgi)).symm.trans
      (mem_liftBundle.mp ((mem_liftOldPart _ _).mp hgj)))
  have hsum :
      pmmsValue 1 (liftOldPart (liftBundle a i)) + pmmsValue 1 (liftOldPart (liftBundle a j))
        ≤ pmmsValue 1 univ := by
    simp only [pmmsValue, ← sum_union hd]
    exact sum_le_sum_of_subset (subset_univ _)
  have htotal := pmmsRowTotal 1
  omega

theorem liftHolder_singleton_of_small_free {k : ℕ} {a : LiftGood k → LiftAgent k}
    {i : LiftAgent k} (hi : i ∈ liftFree a) (hrow : liftRow i = 1)
    (hown : liftValue i (liftBundle a i) ≤ 550000000000000000)
    (unblocked : ¬ LiftBlocked a) (g : Fin k) :
    liftBundle a (a (.inr g)) = {Sum.inr g} := by
  have hne : i ≠ a (.inr g) := Ne.symm (mem_liftFree.mp hi g)
  refine eq_singleton_iff_unique_mem.mpr ⟨mem_liftBundle.mpr rfl, ?_⟩
  intro h hh
  by_contra hneq
  have hga : Sum.inr g ∈ liftBundle a (a (.inr g)) := mem_liftBundle.mpr rfl
  have hs : ({Sum.inr g} : Finset (LiftGood k)) ⊆ liftPool a i (a (.inr g)) :=
    singleton_subset_iff.mpr (mem_union_right _ hga)
  have ht : insert h (liftBundle a i) ⊆ liftPool a i (a (.inr g)) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_union_right _ hh
    · exact mem_union_left _ hx
  have hd : Disjoint ({Sum.inr g} : Finset (LiftGood k)) (insert h (liftBundle a i)) := by
    simp [Finset.disjoint_singleton_left, Ne.symm hneq, mem_liftFree.mp hi g]
  have hhnot : h ∉ liftBundle a i := by
    rw [mem_liftBundle]
    exact fun eq => hne (eq.symm.trans (mem_liftBundle.mp hh))
  have hweight : 25923346926757680 ≤ liftWeights i h := by
    cases h with
    | inl h => simpa [liftWeights, hrow] using pmmsRowOneMinimum h
    | inr h => simp [liftWeights, hrow]
  have hleft : liftValue i {Sum.inr g} = 2000000000000000000 := by
    simp [liftValue, liftWeights, hrow]
  have hright :
      liftValue i (insert h (liftBundle a i)) =
        liftWeights i h + liftValue i (liftBundle a i) := by
    simp [liftValue, Finset.sum_insert hhnot]
  apply unblocked
  apply liftBlock_of_parts hne hd hs ht
  · rw [hleft, hright, lt_min_iff]
    omega
  · rw [hleft, hright]
    omega

theorem liftSmall_holder_blocks {k : ℕ} {a : LiftGood k → LiftAgent k}
    (singletons : ∀ g : Fin k, liftBundle a (a (.inr g)) = {Sum.inr g})
    {g : Fin k} (hrow : liftRow (a (.inr g)) ≠ 1) :
    LiftBlocked a := by
  let i := a (.inr g)
  have hinj : Function.Injective (fun h : Fin k => a (.inr h)) := by
    intro x y hxy
    have hy : Sum.inr y ∈ liftBundle a (a (.inr x)) := mem_liftBundle.mpr hxy.symm
    rw [singletons x, mem_singleton] at hy
    exact Sum.inr.inj hy.symm
  have hholders : (liftHolders a).card = k := by
    rw [liftHolders, card_image_of_injective _ hinj]
    simp
  have hfree : (liftFree a).card = 3 := by
    have h := card_sdiff_add_card_eq_card (subset_univ (liftHolders a))
    rw [hholders] at h
    have : (liftFree a).card + k = 3 + k := by simpa [liftFree] using h
    omega
  have hmap : Set.MapsTo (fun h : Fin 9 => a (.inl h))
      (↑(univ : Finset (Fin 9)) : Set (Fin 9)) (↑(liftFree a) : Set (LiftAgent k)) := by
    intro x _
    change a (.inl x) ∈ liftFree a
    apply mem_liftFree.mpr
    intro y hy
    have hx : Sum.inl x ∈ liftBundle a (a (.inr y)) := mem_liftBundle.mpr hy.symm
    rw [singletons y, mem_singleton] at hx
    cases hx
  obtain ⟨x, _, y, _, hxy, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp [hfree]) hmap
  let j := a (.inl x)
  have hij : i ≠ j := by
    intro h
    have hx : Sum.inl x ∈ liftBundle a i := mem_liftBundle.mpr h.symm
    rw [show liftBundle a i = {Sum.inr g} from singletons g, mem_singleton] at hx
    cases hx
  have hs : ({Sum.inl x} : Finset (LiftGood k)) ⊆ liftPool a i j :=
    singleton_subset_iff.mpr (mem_union_right _ (mem_liftBundle.mpr rfl))
  have ht : ({Sum.inl y} : Finset (LiftGood k)) ⊆ liftPool a i j :=
    singleton_subset_iff.mpr (mem_union_right _ (mem_liftBundle.mpr heq.symm))
  have hd : Disjoint ({Sum.inl x} : Finset (LiftGood k)) {Sum.inl y} := by simp [hxy]
  have ho : liftValue i (liftBundle a i) = 1 := by
    rw [show liftBundle a i = {Sum.inr g} from singletons g]
    simp [liftValue, liftWeights, i, hrow]
  have hval (z : Fin 9) : 2 ≤ liftValue i {Sum.inl z} := by
    simpa [liftValue, liftWeights] using pmmsSmallRowMinimum (liftRow i) z
  apply liftBlock_of_parts hij hd hs ht
  · rw [lt_min_iff]
    exact ⟨by have h := hval x; omega, by have h := hval y; omega⟩
  · rw [ho]
    have hx := hval x
    have hy := hval y
    omega

theorem liftCore_exists {k : ℕ} (a : LiftGood k → LiftAgent k)
    (unblocked : ¬ LiftBlocked a) : ∃ i : LiftAgent k,
      liftRow i = 1 ∧ liftFree a = insert i liftSmall := by
  have hfree := liftFree_card a
  have hsmall : (liftSmall : Finset (LiftAgent k)).card = 2 := liftSmall_card
  have hex : ∃ i ∈ liftFree a, i ∉ liftSmall := by
    by_contra! h
    have hc := card_le_card (show liftFree a ⊆ liftSmall from fun i hi => h i hi)
    omega
  obtain ⟨i, hi, hlarge⟩ := hex
  refine ⟨i, (liftRow_eq_one i).2 hlarge, ?_⟩
  have hsubset : liftFree a ⊆ insert i liftSmall := by
    intro j hj
    rw [mem_insert]
    by_contra! hf
    have htwo := liftTwoBigFree hi hj ((liftRow_eq_one i).2 hlarge)
      ((liftRow_eq_one j).2 hf.2) hf.1.symm
    have hsingle : ∀ g : Fin k, liftBundle a (a (.inr g)) = {Sum.inr g} := by
      rcases htwo with h | h
      · exact liftHolder_singleton_of_small_free hi ((liftRow_eq_one i).2 hlarge) h unblocked
      · exact liftHolder_singleton_of_small_free hj ((liftRow_eq_one j).2 hf.2) h unblocked
    have hsf : (liftSmall : Finset (LiftAgent k)) ⊆ liftFree a := by
      intro l hl
      apply mem_liftFree.mpr
      intro g hab
      have hrow : liftRow (a (.inr g)) ≠ 1 := by
        rw [hab]
        exact fun h => (liftRow_eq_one l).mp h hl
      exact unblocked (liftSmall_holder_blocks hsingle hrow)
    have hcover : insert i (insert j (liftSmall : Finset (LiftAgent k))) ⊆ liftFree a :=
      insert_subset hi (insert_subset hj hsf)
    have hsingleInj : Function.Injective (fun g : Fin k => a (.inr g)) := by
      intro g f h
      have hmem : Sum.inr f ∈ liftBundle a (a (.inr g)) := mem_liftBundle.mpr h.symm
      rw [hsingle g, mem_singleton] at hmem
      exact (Sum.inr.inj hmem).symm
    have hholders : (liftHolders a).card = k := by
      rw [liftHolders, card_image_of_injective _ hsingleInj]
      simp
    have hsum := card_sdiff_add_card_eq_card (subset_univ (liftHolders a))
    have hcount : (liftFree a).card + k = 3 + k := by simpa [liftFree, hholders] using hsum
    have hc := card_le_card hcover
    rw [card_insert_of_notMem (by simpa [hlarge] using hf.1.symm),
      card_insert_of_notMem hf.2, hsmall] at hc
    omega
  apply eq_of_subset_of_card_le hsubset
  rw [card_insert_of_notMem hlarge, hsmall]
  omega
