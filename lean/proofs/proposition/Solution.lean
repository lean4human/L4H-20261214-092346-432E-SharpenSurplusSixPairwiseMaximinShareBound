import Target
import PMMSUpper

open Finset

theorem wishpool_solution : wishpool_target_prop := by
  classical
  let q : ℚ := 16686127597476857 / 16905586281872770
  refine ⟨q, by norm_num [q], by norm_num [q, WuSurplusSix.malekBarrier], ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  let agents : LiftAgent k ≃ Fin (3 + k) := finSumFinEquiv
  let goods : LiftGood k ≃ Fin (3 + k + 6) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let weights : WuSurplusSix.Weights (3 + k) :=
    fun i g => liftWeights (agents.symm i) (goods.symm g)
  refine ⟨weights, fun i g => liftWeights_pos _ _, ?_⟩
  intro owner
  let a (g : LiftGood k) := agents.symm (owner (goods g))
  obtain ⟨i, j, cut, hij, hpositive, hbound⟩ := liftUpper a
  let pool := liftPool a i j
  let left := pool ∩ cut
  let part := left.map goods.toEmbedding
  have mappedBundle (t : LiftAgent k) :
      (liftBundle a t).map goods.toEmbedding = WuSurplusSix.bundle owner (agents t) := by
    ext g
    obtain ⟨g, rfl⟩ := goods.surjective g
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply,
      mem_liftBundle, a, WuSurplusSix.bundle, mem_filter, mem_univ, true_and]
    exact agents.symm_apply_eq
  have mappedPool :
      pool.map goods.toEmbedding =
        WuSurplusSix.bundle owner (agents i) ∪ WuSurplusSix.bundle owner (agents j) := by
    simp [pool, liftPool, Finset.map_union, mappedBundle]
  have mappedValue (u : LiftAgent k) (s : Finset (LiftGood k)) :
      WuSurplusSix.value weights (agents u) (s.map goods.toEmbedding) = liftValue u s := by
    simp [WuSurplusSix.value, weights, liftValue, Finset.sum_map]
  have hpart : part ⊆
      WuSurplusSix.bundle owner (agents i) ∪ WuSurplusSix.bundle owner (agents j) := by
    rw [← mappedPool]
    exact Finset.map_subset_map.mpr inter_subset_left
  have mappedRight : (pool \ cut).map goods.toEmbedding =
      (WuSurplusSix.bundle owner (agents i) ∪ WuSurplusSix.bundle owner (agents j)) \ part := by
    dsimp only [part]
    rw [← mappedPool, ← Finset.map_sdiff]
    congr 1
    ext g
    simp [left]
  refine ⟨agents i, agents j, part, agents.injective.ne hij, hpart, ?_, ?_⟩
  · rw [← mappedRight]
    dsimp only [part]
    rw [mappedValue, mappedValue]
    exact hpositive
  · rw [← mappedRight, ← mappedBundle]
    dsimp only [part]
    rw [mappedValue, mappedValue, mappedValue]
    change (liftValue i (liftBundle a i) : ℚ) ≤ q * (liftCutValue a i j cut : ℚ)
    dsimp only [q]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℚ) < 16905586281872770)]
    exact_mod_cast (by simpa [Nat.mul_comm] using hbound :
      liftValue i (liftBundle a i) * 16905586281872770 ≤
        16686127597476857 * liftCutValue a i j cut)
