import SweepAdjacentSwap
import SweepDirections

namespace SweepGapSigns

open SweepAdjacentSwap SweepOrder

noncomputable def gapSigns {g : ℕ} (a : Forms605 2 (g + 2)) (vertical : E605 2)
    (order : Equiv.Perm (Fin (g + 2))) (cut : Fin (g + 1)) (j : Fin (g + 2)) : Bool :=
  if (order.symm j).val ≤ cut.val then decide (a j vertical < 0)
  else decide (0 < a j vertical)

theorem residual_eq {g : ℕ} (a : Forms605 2 (g + 2)) (b : Fin (g + 2) → ℝ)
    (e d : E605 2) (hDir : ∀ j, a j d ≠ 0) (j : Fin (g + 2)) (x y : ℝ) :
    a j (x • e + y • d) - b j = a j d *
      (y - heightAt (fun k => -(a k e) / a k d) (fun k => b k / a k d) x j) := by
  simp only [map_add, map_smul, smul_eq_mul, heightAt]
  field_simp [hDir j]
  ring

/-! The signs at a fixed gap depend on which labels are below it.
    The normalization accounts for the sign of each line's vertical coefficient. -/
theorem gapSigns_constant_before_crossing {m g : ℕ}
    (a : Forms605 2 (g + 2)) (d : E605 2) (rank : Fin m → Fin (g + 1))
    (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
    (hStep : ∀ t, order t.succ = (swapAt (rank t)).trans (order t.castSucc))
    (cut : Fin (g + 1)) (t : Fin (m + 1))
    (hBefore : ∀ u : Fin m, u.val < t.val → rank u ≠ cut) :
    gapSigns a d (order t) cut = gapSigns a d (order 0) cut := by
  funext j
  unfold gapSigns
  have he := labels_below_gap_constant_before_crossing rank order hStep cut j t hBefore
  simp [he]

private theorem line_in_gap_height {g : ℕ} (height : Fin (g + 2) → ℝ)
    (order : Equiv.Perm (Fin (g + 2))) (hOrder : StrictMono (height ∘ order))
    (cut : Fin (g + 1)) (j : Fin (g + 2)) :
    (((order.symm j).val ≤ cut.val) → height j ≤ height (order cut.castSucc)) ∧
      ((¬ (order.symm j).val ≤ cut.val) → height (order cut.succ) ≤ height j) := by
  constructor
  · intro hj
    have hLe : order.symm j ≤ cut.castSucc := hj
    simpa [Function.comp_apply] using hOrder.monotone hLe
  · intro hj
    have hLe : cut.succ ≤ order.symm j := by
      change cut.val + 1 ≤ (order.symm j).val
      omega
    simpa [Function.comp_apply] using hOrder.monotone hLe

/-- At a slice with distinct heights, every point between the two
boundary heights satisfies the closed signs of its gap. Strict
inequalities to the boundaries give a strict sign witness. -/
theorem point_between_gap_lines {g : ℕ} {a : Forms605 2 (g + 2)} {b : Fin (g + 2) → ℝ}
    (e d : E605 2) (hDir : ∀ j, a j d ≠ 0) (x y : ℝ)
    (order : Equiv.Perm (Fin (g + 2))) (cut : Fin (g + 1))
    (hOrder : StrictMono (heightAt (fun j => -(a j e) / a j d) (fun j => b j / a j d) x ∘ order))
    (hBelow : heightAt (fun j => -(a j e) / a j d) (fun j => b j / a j d) x (order cut.castSucc) ≤ y)
    (hAbove : y ≤ heightAt (fun j => -(a j e) / a j d) (fun j => b j / a j d) x (order cut.succ)) :
    x • e + y • d ∈ region605 a b (gapSigns a d order cut) := by
  let height := heightAt (fun j => -(a j e) / a j d) (fun j => b j / a j d) x
  intro j
  have hResid := residual_eq a b e d hDir j x y
  change a j (x • e + y • d) - b j = a j d * (y - height j) at hResid
  have hCmp := line_in_gap_height height order hOrder cut j
  change (if gapSigns a d order cut j then a j (x • e + y • d) ≤ b j else _)
  unfold gapSigns
  by_cases hPosition : (order.symm j).val ≤ cut.val
  · have hHeight : height j ≤ y := (hCmp.1 hPosition).trans hBelow
    rcases lt_or_gt_of_ne (hDir j) with hNeg | hPos
    · simp only [ite_eq_left hPosition, hNeg, decide_true, ite_true]
      linarith [mul_nonpos_of_nonpos_of_nonneg hNeg.le (sub_nonneg.mpr hHeight)]
    · have hNeg : ¬ a j d < 0 := not_lt_of_ge hPos.le
      simp only [ite_eq_left hPosition, hNeg, decide_false, Bool.false_eq_true, ite_false]
      linarith [mul_nonneg hPos.le (sub_nonneg.mpr hHeight)]
  · have hHeight : y ≤ height j := hAbove.trans (hCmp.2 hPosition)
    rcases lt_or_gt_of_ne (hDir j) with hNeg | hPos
    · have hPos : ¬ 0 < a j d := not_lt_of_ge hNeg.le
      simp only [ite_eq_right hPosition, hPos, decide_false, Bool.false_eq_true, ite_false]
      linarith [mul_nonneg_of_nonpos_of_nonpos hNeg.le (sub_nonpos.mpr hHeight)]
    · simp only [ite_eq_right hPosition, hPos, decide_true, ite_true]
      linarith [mul_nonpos_of_nonneg_of_nonpos hPos.le (sub_nonpos.mpr hHeight)]

/-- The whole vertical interval in the gap belongs to its original
left sign region until the first crossing at that gap. -/
theorem gap_interval_in_entry_region {m g : ℕ}
    {a : Forms605 2 (g + 2)} {b : Fin (g + 2) → ℝ}
    (e d : E605 2) (hDir : ∀ j, a j d ≠ 0)
    (rank : Fin m → Fin (g + 1)) (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
    (hStep : ∀ t, order t.succ = (swapAt (rank t)).trans (order t.castSucc))
    (cut : Fin (g + 1)) (t : Fin (m + 1))
    (hBefore : ∀ u : Fin m, u.val < t.val → rank u ≠ cut)
    (x y : ℝ)
    (hOrder : StrictMono (heightAt (fun j => -(a j e) / a j d) (fun j => b j / a j d) x ∘ order t))
    (hBelow : heightAt (fun j => -(a j e) / a j d) (fun j => b j / a j d) x
      (order t cut.castSucc) ≤ y)
    (hAbove : y ≤ heightAt (fun j => -(a j e) / a j d) (fun j => b j / a j d) x
      (order t cut.succ)) :
    x • e + y • d ∈ region605 a b (gapSigns a d (order 0) cut) := by
  rw [← gapSigns_constant_before_crossing a d rank order hStep cut t hBefore]
  exact point_between_gap_lines e d hDir x y (order t) cut hOrder hBelow hAbove

/-- A far-left or far-right gap determines a genuine unbounded region.
The sign of horizontal determines which slope order is used. -/
theorem gap_region_unbounded_of_slope_order {g : ℕ} (a : Forms605 2 (g + 2))
    (b : Fin (g + 2) → ℝ) (e d : E605 2) (hDir : ∀ j, a j d ≠ 0)
    (horizontal : ℝ) (order : Equiv.Perm (Fin (g + 2))) (cut : Fin (g + 1))
    (hOrder : StrictMono ((fun j => horizontal * (-(a j e) / a j d)) ∘ order)) :
    (∃ p : E605 2, ∀ j, if gapSigns a d order cut j then a j p < b j else b j < a j p) ∧
      ¬ bounded605 (region605 a b (gapSigns a d order cut)) := by
  let slopes (j : Fin (g + 2)) := horizontal * (-(a j e) / a j d)
  let midpoint := (slopes (order cut.castSucc) + slopes (order cut.succ)) / 2
  have hTwo : slopes (order cut.castSucc) < slopes (order cut.succ) :=
    hOrder (Nat.lt_succ_self _)
  let ray : E605 2 := horizontal • e + midpoint • d
  have hRay (j : Fin (g + 2)) : a j ray = a j d * (midpoint - slopes j) := by
    have he := residual_eq a (fun _ => 0) e d hDir j horizontal midpoint
    simpa [ray, heightAt, slopes, mul_comm horizontal] using he
  apply SweepDirections.strict_direction_realizes_unbounded (by omega)
    (d := ray)
  intro j
  have hCmp := line_in_gap_height slopes order hOrder cut j
  unfold SweepDirections.signedNormal gapSigns
  by_cases hPosition : (order.symm j).val ≤ cut.val
  · have hDiff : 0 < midpoint - slopes j := by
      have hLow := hCmp.1 hPosition
      dsimp [midpoint]
      linarith
    rcases lt_or_gt_of_ne (hDir j) with hNeg | hPos
    · simp only [ite_eq_left hPosition, hNeg, decide_true, ite_true, LinearMap.neg_apply, hRay]
      exact neg_pos.mpr (mul_neg_of_neg_of_pos hNeg hDiff)
    · have hNeg : ¬ a j d < 0 := not_lt_of_ge hPos.le
      simp only [ite_eq_left hPosition, hNeg, decide_false, Bool.false_eq_true, ite_false, hRay]
      exact mul_pos hPos hDiff
  · have hDiff : midpoint - slopes j < 0 := by
      have hHigh := hCmp.2 hPosition
      dsimp [midpoint]
      linarith
    rcases lt_or_gt_of_ne (hDir j) with hNeg | hPos
    · have hPos : ¬ 0 < a j d := not_lt_of_ge hNeg.le
      simp only [ite_eq_right hPosition, hPos, decide_false, Bool.false_eq_true, ite_false, hRay]
      exact mul_pos_of_neg_of_neg hNeg hDiff
    · simp only [ite_eq_right hPosition, hPos, decide_true, ite_true, LinearMap.neg_apply, hRay]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg hPos hDiff)

end SweepGapSigns
