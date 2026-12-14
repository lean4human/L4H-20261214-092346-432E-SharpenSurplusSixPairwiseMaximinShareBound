import Mathlib

open Finset

def pmmsWeights : Fin 3 → Fin 9 → ℕ :=
  ![![62770991794692959, 14761777126521755, 91262372765115340, 38988107390486080, 48389985001994730, 134635125352554060, 203127756514870900, 198299665458160800, 207764218595603400],
    ![25923346926757680, 30677611060256172, 39714062107364154, 55395230048894080, 86422169914682210, 152540739788151970, 172356618452901460, 187834222410975300, 249135999290016950],
    ![63249022418272490, 9162016457456842, 99482355945885980, 58668014189544060, 67830030647000900, 122268461014515970, 190157959699022940, 171952862859121340, 217229276769179580]]

def pmmsValue (i : Fin 3) (s : Finset (Fin 9)) : ℕ :=
  s.sum (pmmsWeights i)

def pmmsMask (m : ℕ) : Finset (Fin 9) :=
  univ.filter fun g => m.testBit g.val

def pmmsBundle (a : Fin 9 → Fin 3) (i : Fin 3) : Finset (Fin 9) :=
  univ.filter fun g => a g = i

theorem pmmsWeights_pos (i : Fin 3) (g : Fin 9) : 0 < pmmsWeights i g := by
  fin_cases i <;> fin_cases g <;> decide

theorem pmmsRowTotal (i : Fin 3) : pmmsValue i univ < 1100000000000000000 := by
  fin_cases i <;> decide

theorem pmmsRowOneMinimum (g : Fin 9) : 25923346926757680 ≤ pmmsWeights 1 g := by
  fin_cases g <;> decide

theorem pmmsSmallRowMinimum (i : Fin 3) (g : Fin 9) : 2 ≤ pmmsWeights i g := by
  fin_cases i <;> fin_cases g <;> decide

inductive PMMSCertificate where
  | block (i j : Fin 3) (cut : ℕ)
  | split (good : Fin 9) (zero one two : PMMSCertificate)

def pmmsPossibleOwn (p : Fin 9 → Option (Fin 3)) (i : Fin 3) :
    Finset (Fin 9) := univ.filter fun g => p g = none ∨ p g = some i

def pmmsAssignedPool (p : Fin 9 → Option (Fin 3)) (i j : Fin 3) :
    Finset (Fin 9) := univ.filter fun g => p g = some i ∨ p g = some j

def PMMSCertificate.check (p : Fin 9 → Option (Fin 3)) : PMMSCertificate → Bool
  | .block i j cut =>
    let pool := pmmsAssignedPool p i j
    let t := pmmsMask cut
    let v := min (pmmsValue i (pool ∩ t)) (pmmsValue i (pool \ t))
    decide (i ≠ j ∧ 0 < v ∧ 16905586281872770 * pmmsValue i (pmmsPossibleOwn p i) ≤ 16686127597476857 * v)
  | .split g c0 c1 c2 =>
    c0.check (Function.update p g (some 0)) &&
      (c1.check (Function.update p g (some 1)) &&
        c2.check (Function.update p g (some 2)))

theorem PMMSCertificate.sound (c : PMMSCertificate)
    (a : Fin 9 → Fin 3) (p : Fin 9 → Option (Fin 3))
    (extendsPrefix : ∀ g i, p g = some i → a g = i)
    (valid : c.check p = true) :
    ∃ i j : Fin 3, ∃ s t : Finset (Fin 9),
      i ≠ j ∧ Disjoint s t ∧ s ⊆ pmmsBundle a i ∪ pmmsBundle a j ∧
      t ⊆ pmmsBundle a i ∪ pmmsBundle a j ∧
      0 < min (pmmsValue i s) (pmmsValue i t) ∧
      16905586281872770 * pmmsValue i (pmmsBundle a i) ≤ 16686127597476857 * min (pmmsValue i s) (pmmsValue i t) := by
  induction c generalizing p with
  | block i j cut =>
    have facts := of_decide_eq_true valid
    change i ≠ j ∧
      0 < min (pmmsValue i (pmmsAssignedPool p i j ∩ pmmsMask cut))
        (pmmsValue i (pmmsAssignedPool p i j \ pmmsMask cut)) ∧
      16905586281872770 * pmmsValue i (pmmsPossibleOwn p i) ≤
        16686127597476857 * min (pmmsValue i (pmmsAssignedPool p i j ∩ pmmsMask cut))
          (pmmsValue i (pmmsAssignedPool p i j \ pmmsMask cut)) at facts
    have poolSub : pmmsAssignedPool p i j ⊆ pmmsBundle a i ∪ pmmsBundle a j := by
      intro g h
      rw [pmmsAssignedPool, mem_filter] at h
      simpa only [mem_union, pmmsBundle, mem_filter, mem_univ, true_and] using
        h.2.imp (extendsPrefix g i) (extendsPrefix g j)
    have ownSub : pmmsBundle a i ⊆ pmmsPossibleOwn p i := by
      intro g hg
      simp only [pmmsBundle, mem_filter, mem_univ, true_and] at hg
      simp only [pmmsPossibleOwn, mem_filter, mem_univ, true_and]
      cases eq : p g with
      | none => exact Or.inl rfl
      | some k =>
        have hk := extendsPrefix g k eq
        exact Or.inr (congrArg some (hk.symm.trans hg))
    refine ⟨i,j,_,_,facts.1, ?_, inter_subset_left.trans poolSub,
      sdiff_subset.trans poolSub, facts.2.1, ?_⟩
    · rw [Finset.disjoint_left]
      intro g hg h
      exact (mem_sdiff.mp h).2 (mem_inter.mp hg).2
    · exact (Nat.mul_le_mul_left _ (sum_le_sum_of_subset ownSub)).trans facts.2.2
  | split g c0 c1 c2 ih0 ih1 ih2 =>
    simp only [check, Bool.and_eq_true] at valid
    have extend (x : Fin 3) (hx : a g = x) :
        ∀ h i, Function.update p g (some x) h = some i → a h = i := by
      intro h i hi
      by_cases eq : h = g
      · subst h
        simpa [Function.update_self, hx] using hi
      · rw [Function.update_of_ne eq] at hi
        exact extendsPrefix h i hi
    generalize eq : a g = x
    fin_cases x
    · exact ih0 _ (extend 0 eq) valid.1
    · exact ih1 _ (extend 1 eq) valid.2.1
    · exact ih2 _ (extend 2 eq) valid.2.2
