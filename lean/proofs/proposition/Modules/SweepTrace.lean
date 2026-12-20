import SweepAdjacentSwap

namespace SweepTrace

open SweepAdjacentSwap

private noncomputable def slice {m : ℕ} (time : Fin m → ℝ) (B : ℝ)
    (k : Fin (m + 1)) : ℝ :=
  if k.val = 0 then -B
  else if hk : k.val < m then
    (time ⟨k.val - 1, by omega⟩ + time ⟨k.val, hk⟩) / 2
  else B

private theorem slice_separates {m : ℕ} (time : Fin m → ℝ) (hTime : StrictMono time)
    (B : ℝ) (hB : ∀ t, |time t| < B) (k : Fin (m + 1)) :
    (∀ t : Fin m, t.val < k.val → time t < slice time B k) ∧
      (∀ t : Fin m, k.val ≤ t.val → slice time B k < time t) := by
  unfold slice
  split
  · next hk =>
    refine ⟨fun t ht => by omega, fun t _ => ?_⟩
    linarith [hB t, neg_abs_le (time t)]
  · next hk =>
    split
    · next hk' =>
      let left : Fin m := ⟨k.val - 1, by omega⟩
      let right : Fin m := ⟨k.val, hk'⟩
      change (∀ t : Fin m, t.val < k.val → time t < (time left + time right) / 2) ∧
        (∀ t : Fin m, k.val ≤ t.val → (time left + time right) / 2 < time t)
      have hlt : left < right := by change k.val - 1 < k.val; omega
      have hBetween := hTime hlt
      constructor
      · intro t ht
        have hle : t ≤ left := by change t.val ≤ k.val - 1; omega
        linarith [hTime.monotone hle]
      · intro t ht
        have hle : right ≤ t := ht
        linarith [hTime.monotone hle]
    · next hk' =>
      refine ⟨fun t _ => ?_, fun t ht => by have := t.isLt; omega⟩
      exact (le_abs_self (time t)).trans_lt (hB t)

/-- Enumerating the distinct abscissas of all pair crossings produces
the finite adjacent-swap orders used by the two-sweep proof. -/
theorem exists_ordered_trace {g m : ℕ} (hm : 0 < m)
    (slope offset : Fin (g + 2) → ℝ) (hSlope : Function.Injective slope)
    (time : Fin m → ℝ) (hTime : StrictMono time)
    (a b : Fin m → Fin (g + 2))
    (hCross : ∀ t, heightAt slope offset (time t) (a t) = heightAt slope offset (time t) (b t))
    (hLocalSlope : ∀ t, slope (b t) < slope (a t))
    (hComplete : ∀ x i j, i ≠ j → heightAt slope offset x i = heightAt slope offset x j →
      ∃ t, time t = x ∧ ((i = a t ∧ j = b t) ∨ (i = b t ∧ j = a t))) :
    ∃ (rank : Fin m → Fin (g + 1)) (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
      (sample : Fin (m + 1) → ℝ),
      (∀ t, order t.succ = (SweepOrder.swapAt (rank t)).trans (order t.castSucc)) ∧
      (∀ i, order (Fin.last m) i = order 0 i.rev) ∧
      Function.Injective (SweepOrder.crossingLabels rank order) ∧
      (∀ t, SweepOrder.crossingLabels rank order t = {a t, b t}) ∧
      (∀ k, StrictMono (heightAt slope offset (sample k) ∘ order k)) ∧
      (∀ (k : Fin (m + 1)) (t : Fin m), (t.val < k.val → time t < sample k) ∧
        (k.val ≤ t.val → sample k < time t)) ∧
      StrictAnti (slope ∘ order 0) ∧ StrictMono (slope ∘ order (Fin.last m)) := by
  classical
  obtain ⟨radius, farOrder, hRadius, hFarSlope, hFarLeft, hFarRight⟩ :=
    far_left_right_orders_reverse slope offset hSlope
  let B := radius + 1 + ∑ t, |time t|
  have hB (t : Fin m) : |time t| < B := by
    have hSum : |time t| ≤ ∑ q, |time q| :=
      Finset.single_le_sum (f := fun q => |time q|) (fun _ _ => abs_nonneg _) (Finset.mem_univ t)
    dsimp [B]
    linarith
  have hRadiusB : radius ≤ B := by
    have hSum : 0 ≤ ∑ t, |time t| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    dsimp [B]
    linarith
  let sample := slice time B
  have hSample (k : Fin (m + 1)) := slice_separates time hTime B hB k
  have hHeight (k : Fin (m + 1)) : Function.Injective (heightAt slope offset (sample k)) := by
    intro i j he
    by_contra hij
    obtain ⟨t, ht, _⟩ := hComplete (sample k) i j hij he
    rcases lt_or_ge t.val k.val with hlt | hge
    · exact ((hSample k).1 t hlt).ne ht
    · exact ((hSample k).2 t hge).ne ht.symm
  choose order hSorted using fun k => exists_sorted_order _ (hHeight k)
  have hEvent (t : Fin m) :
      ∃ r : Fin (g + 1), order t.castSucc r.castSucc = a t ∧ order t.castSucc r.succ = b t ∧
        order t.succ = (SweepOrder.swapAt r).trans (order t.castSucc) := by
    have hL : sample t.castSucc < time t := (hSample t.castSucc).2 t le_rfl
    have hR : time t < sample t.succ := (hSample t.succ).1 t (Nat.lt_succ_self _)
    refine orders_swap_across_single_crossing slope offset hL hR (a t) (b t)
      (hLocalSlope t) (hCross t) ?_ _ _ (hSorted _) (hSorted _)
    intro x hx hy i j hij hEqual
    obtain ⟨q, hq, hPair⟩ := hComplete x i j hij hEqual
    have hqt : q = t := by
      apply Fin.ext
      rcases lt_trichotomy q.val t.val with hl | he | hg
      · have h := (hSample t.castSucc).1 q hl
        linarith
      · exact he
      · have h := (hSample t.succ).2 q (Nat.succ_le_of_lt hg)
        linarith
    simpa only [hqt] using hPair
  choose rank hA hBLabel hStep using hEvent
  have hLeftVal : sample 0 = -B := by simp [sample, slice]
  have hRightVal : sample (Fin.last m) = B := by
    simp [sample, slice, Nat.ne_of_gt hm]
  have hEnd : order (Fin.last m) = farOrder := by
    apply same_order_of_same_comparisons (heightAt slope offset (sample (Fin.last m)))
    · exact hSorted _
    · rw [hRightVal]
      exact hFarRight B hRadiusB
  have hStart : order 0 = Fin.revPerm.trans farOrder := by
    apply same_order_of_same_comparisons (heightAt slope offset (sample 0))
    · exact hSorted _
    · rw [hLeftVal]
      exact hFarLeft (-B) (neg_le_neg hRadiusB)
  have hCrossingLabels (t : Fin m) : SweepOrder.crossingLabels rank order t = {a t, b t} := by
    simp [SweepOrder.crossingLabels, hA, hBLabel]
  have hSlopeStart : StrictAnti (slope ∘ order 0) := by
    rw [hStart]
    exact fun _ _ h => hFarSlope (Fin.rev_lt_rev.mpr h)
  have hSlopeEnd : StrictMono (slope ∘ order (Fin.last m)) := hEnd.symm ▸ hFarSlope
  refine ⟨rank, order, sample, hStep, fun i => ?_, ?_, hCrossingLabels, hSorted,
    fun k t => ⟨(hSample k).1 t, (hSample k).2 t⟩, hSlopeStart, hSlopeEnd⟩
  · rw [hEnd, hStart]
    simp [Fin.revPerm]
  · intro t q he
    have hLabelEq : ({a t, b t} : Finset (Fin (g + 2))) = {a q, b q} := by
      simpa only [hCrossingLabels] using he
    have hAq : a t = a q ∨ a t = b q := by
      have hMem : a t ∈ ({a t, b t} : Finset (Fin (g + 2))) := by simp
      simpa [hLabelEq] using hMem
    have hBq : b t = a q ∨ b t = b q := by
      have hMem : b t ∈ ({a t, b t} : Finset (Fin (g + 2))) := by simp
      simpa [hLabelEq] using hMem
    have hAgt := hLocalSlope t
    have hQgt := hLocalSlope q
    have htEq := hCross t
    have hqEq := hCross q
    have hAB : a t = a q ∧ b t = b q := by
      rcases hAq with he | he <;> rcases hBq with hf | hf <;>
        rw [he, hf] at hAgt <;> first | exact ⟨he, hf⟩ | (exfalso; linarith)
    rw [hAB.1, hAB.2] at htEq
    apply hTime.injective
    apply mul_left_cancel₀ (sub_ne_zero.mpr hQgt.ne')
    unfold heightAt at htEq hqEq
    rw [sub_mul, sub_mul]
    linarith

end SweepTrace
