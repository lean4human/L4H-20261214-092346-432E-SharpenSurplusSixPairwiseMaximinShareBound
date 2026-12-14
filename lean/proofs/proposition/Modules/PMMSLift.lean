import PMMSCore

open Finset

abbrev LiftAgent (k : ℕ) := Fin 3 ⊕ Fin k
abbrev LiftGood (k : ℕ) := Fin 9 ⊕ Fin k

def liftRow {k : ℕ} (i : LiftAgent k) : Fin 3 :=
  i.elim id (fun _ => 1)

def liftWeights {k : ℕ} (i : LiftAgent k) (g : LiftGood k) : ℕ :=
  g.elim (pmmsWeights (liftRow i)) (fun _ => if liftRow i = 1 then 2000000000000000000 else 1)

def liftBundle {k : ℕ} (a : LiftGood k → LiftAgent k) (i : LiftAgent k) :
    Finset (LiftGood k) :=
  univ.filter (fun g => a g = i)

def liftValue {k : ℕ} (i : LiftAgent k) (s : Finset (LiftGood k)) : ℕ :=
  s.sum (liftWeights i)

def liftOldPart {k : ℕ} (s : Finset (LiftGood k)) : Finset (Fin 9) :=
  univ.filter (fun g => Sum.inl g ∈ s)

def liftOldSet {k : ℕ} (s : Finset (Fin 9)) : Finset (LiftGood k) :=
  s.map ⟨Sum.inl, Sum.inl_injective⟩

theorem liftWeights_pos {k : ℕ} (i : LiftAgent k) (g : LiftGood k) :
    0 < liftWeights i g := by
  cases g with
  | inl g => exact pmmsWeights_pos _ g
  | inr g =>
    unfold liftWeights
    dsimp only [Sum.elim_inr]
    split <;> decide

@[simp] theorem mem_liftBundle {k : ℕ} {a : LiftGood k → LiftAgent k} {i g} :
    g ∈ liftBundle a i ↔ a g = i := by simp [liftBundle]

@[simp] theorem inl_mem_liftOldSet {k : ℕ} (g : Fin 9) (s : Finset (Fin 9)) :
    Sum.inl g ∈ (liftOldSet s : Finset (LiftGood k)) ↔ g ∈ s := by
  simp [liftOldSet]

@[simp] theorem inr_notMem_liftOldSet {k : ℕ} (g : Fin k) (s : Finset (Fin 9)) :
    Sum.inr g ∉ (liftOldSet s : Finset (LiftGood k)) := by
  simp [liftOldSet]

@[simp] theorem mem_liftOldPart {k : ℕ} (g : Fin 9) (s : Finset (LiftGood k)) :
    g ∈ liftOldPart s ↔ Sum.inl g ∈ s := by simp [liftOldPart]

@[simp] theorem liftOldSet_value {k : ℕ} (i : LiftAgent k) (s : Finset (Fin 9)) :
    liftValue i (liftOldSet s) = pmmsValue (liftRow i) s := by
  simp [liftValue, liftOldSet, pmmsValue, liftWeights]

theorem liftOldSet_subset {k : ℕ} (s : Finset (LiftGood k)) :
    liftOldSet (liftOldPart s) ⊆ s := by
  intro g hg
  cases g <;> simpa using hg

theorem liftOldSet_eq_of_no_special {k : ℕ} (s : Finset (LiftGood k))
    (h : ∀ g : Fin k, Sum.inr g ∉ s) : liftOldSet (liftOldPart s) = s := by
  ext g
  cases g with
  | inl g => simp
  | inr g => simp [h]

theorem liftValue_mono {k : ℕ} (i : LiftAgent k) {s t : Finset (LiftGood k)} (h : s ⊆ t) :
    liftValue i s ≤ liftValue i t := sum_le_sum_of_subset h

theorem liftValue_oldPart_le {k : ℕ} (i : LiftAgent k) {s : Finset (LiftGood k)}
    (h : ∀ g : Fin k, Sum.inr g ∉ s) : liftValue i s < 1100000000000000000 := by
  rw [← liftOldSet_eq_of_no_special s h, liftOldSet_value]
  exact (sum_le_sum_of_subset (subset_univ _)).trans_lt (pmmsRowTotal _)

def liftPool {k : ℕ} (a : LiftGood k → LiftAgent k) (i j : LiftAgent k) :
    Finset (LiftGood k) := liftBundle a i ∪ liftBundle a j

def liftCutValue {k : ℕ} (a : LiftGood k → LiftAgent k)
    (i j : LiftAgent k) (cut : Finset (LiftGood k)) : ℕ :=
  min (liftValue i (liftPool a i j ∩ cut)) (liftValue i (liftPool a i j \ cut))

theorem liftBlock_of_parts {k : ℕ} {a : LiftGood k → LiftAgent k} {i j : LiftAgent k}
    {s t : Finset (LiftGood k)} (h : i ≠ j) (hd : Disjoint s t)
    (hs : s ⊆ liftPool a i j) (ht : t ⊆ liftPool a i j)
    (hpos : 0 < min (liftValue i s) (liftValue i t))
    (hle : 16905586281872770 * liftValue i (liftBundle a i) ≤ 16686127597476857 * min (liftValue i s) (liftValue i t)) :
    ∃ i j : LiftAgent k, ∃ cut : Finset (LiftGood k),
      i ≠ j ∧ 0 < liftCutValue a i j cut ∧
        16905586281872770 * liftValue i (liftBundle a i) ≤ 16686127597476857 * liftCutValue a i j cut := by
  have hleft : s ⊆ liftPool a i j ∩ s := fun g hg => mem_inter.mpr ⟨hs hg, hg⟩
  have hright : t ⊆ liftPool a i j \ s := by
    intro g hg
    exact mem_sdiff.mpr ⟨ht hg, fun hgs => Finset.disjoint_left.mp hd hgs hg⟩
  dsimp [liftCutValue]
  have hv := min_le_min (liftValue_mono i hleft) (liftValue_mono i hright)
  exact ⟨i, j, s, h, hpos.trans_le hv, hle.trans (Nat.mul_le_mul_left _ hv)⟩
