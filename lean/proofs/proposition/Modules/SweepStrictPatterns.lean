import SweepGapPatternCount
import SweepAdjacentSwap

namespace SweepStrictPatterns

open SweepAdjacentSwap SweepGapPatternCount SweepOrder

/-- A strict sign region in graph coordinates, represented by the
labels whose lines lie below the point. -/
def Realized {g : ℕ} (slope offset : Fin (g + 2) → ℝ)
    (below : Finset (Fin (g + 2))) : Prop :=
  ∃ x y : ℝ, ∀ i, if i ∈ below then heightAt slope offset x i < y
    else y < heightAt slope offset x i

private theorem exists_sample_index {m : ℕ} (time : Fin m → ℝ)
    (hTime : StrictMono time) (x : ℝ) :
    ∃ k : Fin (m + 1), (∀ t : Fin m, t.val < k.val → time t ≤ x) ∧
      ∀ t : Fin m, k.val ≤ t.val → x < time t := by
  classical
  let next := Finset.univ.filter fun t => x < time t
  by_cases h : next.Nonempty
  · let j := next.min' h
    have hj : j ∈ next := Finset.min'_mem next h
    refine ⟨j.castSucc, ?_, ?_⟩
    · intro t ht
      by_contra! hCross
      have ht' : t ∈ next := by simp [next, hCross]
      exact (not_le_of_gt (show t < j from ht)) (Finset.min'_le _ _ ht')
    · intro t ht
      have hCross : x < time j := (Finset.mem_filter.mp hj).2
      exact hCross.trans_le (hTime.monotone ht)
  · refine ⟨Fin.last m, ?_, ?_⟩
    · intro t _
      by_contra! hCross
      exact h ⟨t, by simp [next, hCross]⟩
    · intro t ht
      exact (Nat.not_le_of_lt t.isLt ht).elim

private theorem separated_is_gap {g : ℕ} {height : Fin (g + 2) → ℝ}
    (order : Equiv.Perm (Fin (g + 2))) (hSort : StrictMono (height ∘ order))
    (below : Finset (Fin (g + 2)))
    (hSep : ∀ i ∈ below, ∀ j ∉ below, height i < height j)
    (hNonempty : below ≠ ∅) (hNotAll : below ≠ Finset.univ) :
    ∃ cut : Fin (g + 1), below = belowGap order cut := by
  classical
  have hOrder {i j : Fin (g + 2)} (hi : i ∈ below) (hj : j ∉ below) :
      order.symm i < order.symm j := by
    apply hSort.lt_iff_lt.mp
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hSep i hi j hj
  obtain ⟨i, hi, hMax⟩ := below.exists_max_image (fun j => (order.symm j).val)
    (Finset.nonempty_iff_ne_empty.mpr hNonempty)
  have hTop : ∃ j, j ∉ below := by
    by_contra! h
    exact hNotAll (Finset.eq_univ_of_forall h)
  obtain ⟨j, hj⟩ := hTop
  have hij : (order.symm i).val < (order.symm j).val := hOrder hi hj
  let cut : Fin (g + 1) := ⟨(order.symm i).val, by have := (order.symm j).isLt; omega⟩
  refine ⟨cut, ?_⟩
  ext l
  rw [mem_belowGap]
  exact ⟨fun hl => hMax l hl, fun hl => by
    by_contra hn
    exact (not_le_of_gt (show (order.symm i).val < (order.symm l).val from hOrder hi hn)) hl⟩

private theorem gap_realized {g : ℕ} (slope offset : Fin (g + 2) → ℝ) (x : ℝ)
    (order : Equiv.Perm (Fin (g + 2))) (hSort : StrictMono (heightAt slope offset x ∘ order))
    (cut : Fin (g + 1)) : Realized slope offset (belowGap order cut) := by
  classical
  let height := heightAt slope offset x
  have hDiff : height (order cut.castSucc) < height (order cut.succ) :=
    hSort (Nat.lt_succ_self _)
  refine ⟨x, (height (order cut.castSucc) + height (order cut.succ)) / 2, fun i => ?_⟩
  by_cases hi : i ∈ belowGap order cut
  · have hi' : order.symm i ≤ cut.castSucc := mem_belowGap.mp hi
    have hBound := hSort.monotone hi'
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hBound
    rw [ite_eq_left hi]
    change height i < _
    linarith
  · have hi' : cut.succ ≤ order.symm i := by
      change cut.val + 1 ≤ (order.symm i).val
      exact Nat.succ_le_of_lt (lt_of_not_ge (fun h => hi (mem_belowGap.mpr h)))
    have hBound := hSort.monotone hi'
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hBound
    rw [ite_eq_right hi]
    change _ < height i
    linarith

private theorem separation_persists_to_sample {g m : ℕ} (slope offset : Fin (g + 2) → ℝ)
    (time : Fin m → ℝ) (sample : Fin (m + 1) → ℝ)
    (hSample : ∀ k (t : Fin m), (t.val < k.val → time t < sample k) ∧
      (k.val ≤ t.val → sample k < time t))
    (hComplete : ∀ x i j, i ≠ j → heightAt slope offset x i = heightAt slope offset x j →
      ∃ t, time t = x)
    (x : ℝ) :
    ∃ k, ∀ i j, heightAt slope offset x i < heightAt slope offset x j →
      heightAt slope offset (sample k) i < heightAt slope offset (sample k) j := by
  have hTime : StrictMono time := by
    intro t u h
    exact ((hSample u.castSucc t).1 h).trans ((hSample u.castSucc u).2 le_rfl)
  obtain ⟨k, hPast, hFuture⟩ := exists_sample_index time hTime x
  refine ⟨k, fun i j hi => ?_⟩
  have hij : i ≠ j := fun h => (lt_irrefl _ (h ▸ hi))
  let z := sample k
  let diff (u : ℝ) := heightAt slope offset u i - heightAt slope offset u j
  have hCont : Continuous diff :=
    ((continuous_const.mul continuous_id).add continuous_const).sub
      ((continuous_const.mul continuous_id).add continuous_const)
  have hNoRoot (u : ℝ) (hu : min x z ≤ u ∧ u ≤ max x z) (he : diff u = 0) : False := by
    obtain ⟨t,ht⟩ := hComplete u i j hij (sub_eq_zero.mp he)
    rcases lt_or_ge t.val k.val with h | h
    · have hx := hPast t h
      have hz := (hSample k t).1 h
      have hn : time t < x := lt_of_le_of_ne hx (fun e =>
        hi.ne (sub_eq_zero.mp ((ht.symm.trans e) ▸ he)))
      exact (not_lt_of_ge hu.1) (ht ▸ lt_min hn hz)
    · have hx := hFuture t h
      have hz := (hSample k t).2 h
      exact (not_lt_of_ge hu.2) (ht ▸ max_lt hx hz)
  have hDiffLt : diff x < 0 := sub_neg.mpr hi
  by_contra! hBad
  have hBad' : 0 ≤ diff z := sub_nonneg.mpr hBad
  rcases le_total x z with hxz | hzx
  · obtain ⟨u, hu, hRoot⟩ := intermediate_value_Icc hxz hCont.continuousOn ⟨hDiffLt.le, hBad'⟩
    exact hNoRoot u (by simpa [min_eq_left hxz, max_eq_right hxz] using hu) hRoot
  · obtain ⟨u, hu, hRoot⟩ := intermediate_value_Icc' hzx hCont.continuousOn ⟨hDiffLt.le, hBad'⟩
    exact hNoRoot u (by simpa [min_eq_right hzx, max_eq_left hzx] using hu) hRoot

/-- The strict sign regions are precisely the two envelope regions
and the distinct interior gap patterns. -/
theorem card_realized_patterns {g m : ℕ} (slope offset : Fin (g + 2) → ℝ)
    (time : Fin m → ℝ) (sample : Fin (m + 1) → ℝ)
    (rank : Fin m → Fin (g + 1)) (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
    (hSample : ∀ k (t : Fin m), (t.val < k.val → time t < sample k) ∧
      (k.val ≤ t.val → sample k < time t))
    (hComplete : ∀ x i j, i ≠ j → heightAt slope offset x i = heightAt slope offset x j →
      ∃ t, time t = x)
    (hSort : ∀ k, StrictMono (heightAt slope offset (sample k) ∘ order k))
    (hStep : ∀ t, order t.succ = (swapAt (rank t)).trans (order t.castSucc))
    (hUnique : Function.Injective (crossingLabels rank order)) :
    {below | Realized slope offset below}.ncard = (g + 3) + m := by
  classical
  let gaps := Set.range (fun p : Fin (m + 1) × Fin (g + 1) => belowGap (order p.1) p.2)
  have hRealized : {below | Realized slope offset below} = insert ∅ (insert Finset.univ gaps) := by
    apply Set.Subset.antisymm
    · intro below hb
      by_cases he : below = ∅
      · exact Or.inl he
      by_cases ha : below = Finset.univ
      · exact Or.inr (Or.inl ha)
      change Realized slope offset below at hb
      obtain ⟨x,y,hy⟩ := hb
      obtain ⟨k, hMatch⟩ := separation_persists_to_sample slope offset time sample hSample hComplete x
      have hSep : ∀ i ∈ below, ∀ j ∉ below,
          heightAt slope offset (sample k) i < heightAt slope offset (sample k) j := by
        intro i hi j hj
        apply hMatch
        exact (by simpa [hi] using hy i : heightAt slope offset x i < y).trans
          (by simpa [hj] using hy j)
      obtain ⟨cut,hc⟩ := separated_is_gap (order k) (hSort k) below hSep he ha
      exact Or.inr (Or.inr ⟨(k,cut), hc.symm⟩)
    · rintro below (rfl | rfl | ⟨⟨k,cut⟩,rfl⟩)
      · let minHeight := heightAt slope offset (sample 0) (order 0 0)
        refine ⟨sample 0, minHeight - 1, fun i => ?_⟩
        have hmin := (hSort 0).monotone (Fin.zero_le ((order 0).symm i))
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at hmin
        simp only [Finset.notMem_empty, ite_false]
        dsimp [minHeight]
        linarith
      · let maxHeight := heightAt slope offset (sample 0) (order 0 (Fin.last (g + 1)))
        refine ⟨sample 0, maxHeight + 1, fun i => ?_⟩
        have hmax := (hSort 0).monotone (Fin.le_last ((order 0).symm i))
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at hmax
        simp only [Finset.mem_univ, ite_true]
        dsimp [maxHeight]
        linarith
      · exact gap_realized slope offset (sample k) (order k) (hSort k) cut
  have hAll : Finset.univ ∉ gaps := by
    rintro ⟨⟨k,cut⟩,he⟩
    change belowGap (order k) cut = Finset.univ at he
    have hMem : order k cut.succ ∈ belowGap (order k) cut := by rw [he]; exact Finset.mem_univ _
    simp [mem_belowGap] at hMem
  have hEmpty : ∅ ∉ insert Finset.univ gaps := by
    rintro (he | ⟨⟨k,cut⟩,he⟩)
    · have hMem : (0 : Fin (g + 2)) ∈ (∅ : Finset _) := he ▸ Finset.mem_univ _
      exact Finset.notMem_empty _ hMem
    · change belowGap (order k) cut = ∅ at he
      have hMem : order k cut.castSucc ∈ belowGap (order k) cut := by simp [mem_belowGap]
      rw [he] at hMem
      exact Finset.notMem_empty _ hMem
  rw [hRealized, Set.ncard_insert_of_notMem hEmpty, Set.ncard_insert_of_notMem hAll]
  change (Set.range _).ncard + 1 + 1 = _
  rw [card_belowGap_patterns rank order hStep hUnique]
  omega

end SweepStrictPatterns
