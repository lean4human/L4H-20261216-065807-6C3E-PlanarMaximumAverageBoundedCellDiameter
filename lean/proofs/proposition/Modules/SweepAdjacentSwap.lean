import SweepOrder
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Preorder.Finite
import Mathlib.Topology.Order.LeftRightLim

namespace SweepAdjacentSwap

open Filter Set
open scoped Topology

theorem same_order_of_same_comparisons {n : ℕ} (height : Fin n → ℝ)
    (left right : Equiv.Perm (Fin n)) (hLeft : StrictMono (height ∘ left))
    (hRight : StrictMono (height ∘ right)) : left = right := by
  have hMono : StrictMono (right.symm ∘ left) := by
    intro x y hxy
    apply hRight.lt_iff_lt.mp
    have h := hLeft hxy
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h
  apply Equiv.ext
  intro x
  exact right.symm.injective (hMono.apply_eq.trans (right.symm_apply_apply x).symm)

private theorem swap_conjugate {n : ℕ} (order : Equiv.Perm (Fin n)) (a b x : Fin n) :
    order (Equiv.swap (order.symm a) (order.symm b) x) = Equiv.swap a b (order x) := by
  simpa only [Equiv.apply_symm_apply] using
    (order.injective.swap_apply (order.symm a) (order.symm b) x).symm

/-- If two line heights reverse order while all other pairwise
comparisons stay fixed, their positions are consecutive and the sorted
order changes by that adjacent swap. -/
theorem order_changes_by_adjacent_swap {g : ℕ}
    (before after : Fin (g + 2) → ℝ) (left right : Equiv.Perm (Fin (g + 2)))
    (hLeft : StrictMono (before ∘ left)) (hRight : StrictMono (after ∘ right))
    (a b : Fin (g + 2)) (hab : before a < before b) (hba : after b < after a)
    (hSame : ∀ x y, ¬ (x = a ∧ y = b) → ¬ (x = b ∧ y = a) →
      (before x < before y ↔ after x < after y)) :
    ∃ r : Fin (g + 1), left r.castSucc = a ∧ left r.succ = b ∧
      right = (SweepOrder.swapAt r).trans left := by
  let p := left.symm a
  let q := left.symm b
  have habNe : a ≠ b := fun he => (lt_irrefl _) (he ▸ hab)
  have hpq : p < q := hLeft.lt_iff_lt.mp (by simpa [p, q, Function.comp_apply] using hab)
  have noBetween (k : Fin (g + 2)) (hak : before a < before k)
      (hkb : before k < before b) : False := by
    have hka : k ≠ a := fun he => (lt_irrefl _) (he ▸ hak)
    have hkbNe : k ≠ b := fun he => (lt_irrefl _) (he ▸ hkb)
    have h1 := (hSame a k (by simp [hkbNe]) (by simp [habNe])).mp hak
    have h2 := (hSame k b (by simp [hka]) (by simp [habNe.symm])).mp hkb
    exact (lt_asymm hba) (h1.trans h2)
  have hpqAdj : q.val = p.val + 1 := by
    change p.val < q.val at hpq
    by_contra h
    have hLt : p.val + 1 < q.val := by omega
    let k : Fin (g + 2) := ⟨p.val + 1, hLt.trans q.isLt⟩
    have hp_lt : p < k := Nat.lt_succ_self _
    have hk_lt : k < q := hLt
    have h1 := hLeft hp_lt
    have h2 := hLeft hk_lt
    exact noBetween (left k)
      (by simpa [p, Function.comp_apply] using h1)
      (by simpa [q, Function.comp_apply] using h2)
  let r : Fin (g + 1) := ⟨p.val, by have := q.isLt; omega⟩
  have hrp : r.castSucc = p := rfl
  have hrq : r.succ = q := Fin.ext hpqAdj.symm
  have beforeInj : Function.Injective before := by
    intro x y he
    exact left.symm.injective (hLeft.injective (by simpa [Function.comp_apply] using he))
  have hBothBelow (k : Fin (g + 2)) (hka : k ≠ a) :
      before k < before a ↔ before k < before b := by
    refine ⟨fun h => h.trans hab, fun h => ?_⟩
    rcases lt_or_gt_of_ne (fun he => hka (beforeInj he)) with hl | hg
    · exact hl
    · exact (noBetween k hg h).elim
  have hBothAbove (k : Fin (g + 2)) (hkb : k ≠ b) :
      before a < before k ↔ before b < before k := by
    refine ⟨fun h => ?_, hab.trans⟩
    rcases lt_or_gt_of_ne (fun he => hkb (beforeInj he)) with hl | hg
    · exact (noBetween k h hl).elim
    · exact hg
  have hTransport (x y : Fin (g + 2)) (hxy : before x < before y) :
      after (Equiv.swap a b x) < after (Equiv.swap a b y) := by
    by_cases hxa : x = a
    · subst x
      by_cases hyb : y = b
      · subst y
        simpa using hba
      · have hya : y ≠ a := fun h => (lt_irrefl _) (h ▸ hxy)
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hya hyb]
        exact (hSame b y (by simp [habNe.symm]) (by simp [hya])).mp
          ((hBothAbove y hyb).mp hxy)
    · by_cases hxb : x = b
      · subst x
        have hya : y ≠ a := fun h => (lt_asymm hab) (h ▸ hxy)
        have hyb : y ≠ b := fun h => (lt_irrefl _) (h ▸ hxy)
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hya hyb]
        exact (hSame a y (by simp [hyb]) (by simp [habNe])).mp (hab.trans hxy)
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
        by_cases hya : y = a
        · subst y
          rw [Equiv.swap_apply_left]
          exact (hSame x b (by simp [hxa]) (by simp [hxb])).mp (hxy.trans hab)
        · by_cases hyb : y = b
          · subst y
            rw [Equiv.swap_apply_right]
            exact (hSame x a (by simp [hxa]) (by simp [hxb])).mp
              ((hBothBelow x hxa).mpr hxy)
          · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
            exact (hSame x y (by simp [hxa]) (by simp [hxb])).mp hxy
  refine ⟨r, by simp [hrp, p], by simp [hrq, q], ?_⟩
  have hNew : StrictMono (after ∘ ((SweepOrder.swapAt r).trans left)) := by
    intro i j hij
    change after (left (SweepOrder.swapAt r i)) < after (left (SweepOrder.swapAt r j))
    rw [SweepOrder.swapAt, hrp, hrq]
    change after (left (Equiv.swap (left.symm a) (left.symm b) i)) <
      after (left (Equiv.swap (left.symm a) (left.symm b) j))
    rw [swap_conjugate, swap_conjugate]
    exact hTransport _ _ (hLeft hij)
  exact same_order_of_same_comparisons after right _ hRight hNew

theorem exists_sorted_order {n : ℕ} (height : Fin n → ℝ)
    (hInj : Function.Injective height) :
    ∃ p : Equiv.Perm (Fin n), StrictMono (height ∘ p) := by
  classical
  let values := Finset.univ.image height
  have hCard : values.card = n := by
    dsimp [values]
    rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
  let encode : Fin n → values := fun i => ⟨height i, Finset.mem_image.mpr ⟨i, by simp, rfl⟩⟩
  have hEncode : Function.Bijective encode := by
    refine ⟨fun i j h => hInj (congrArg Subtype.val h), ?_⟩
    intro y
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp y.property
    exact ⟨i, Subtype.ext hi⟩
  let e := Equiv.ofBijective encode hEncode
  let sorted := values.orderIsoOfFin hCard
  refine ⟨sorted.toEquiv.trans e.symm, ?_⟩
  have hEq (i : Fin n) : height (e.symm (sorted i)) = (sorted i).val :=
    congrArg Subtype.val (e.apply_symm_apply (sorted i))
  intro i j hij
  change height (e.symm (sorted i)) < height (e.symm (sorted j))
  rw [hEq, hEq]
  exact sorted.strictMono hij

def heightAt {g : ℕ} (slope offset : Fin (g + 2) → ℝ) (t : ℝ) (i : Fin (g + 2)) : ℝ :=
  slope i * t + offset i

/-- Close to an isolated crossing of two nonparallel lines, the sorted
orders on either side differ by exactly one adjacent swap. -/
theorem isolated_crossing_swaps_adjacent {g : ℕ}
    (slope offset : Fin (g + 2) → ℝ) (c : ℝ) (a b : Fin (g + 2))
    (hSlope : slope b < slope a) (hCross : heightAt slope offset c a = heightAt slope offset c b)
    (hIsolated : ∀ i j, i ≠ j → heightAt slope offset c i = heightAt slope offset c j →
      (i = a ∧ j = b) ∨ (i = b ∧ j = a)) :
    ∃ (x y : ℝ) (left right : Equiv.Perm (Fin (g + 2))) (r : Fin (g + 1)),
      x < c ∧ c < y ∧ StrictMono (heightAt slope offset x ∘ left) ∧
        StrictMono (heightAt slope offset y ∘ right) ∧
        left r.castSucc = a ∧ left r.succ = b ∧ right = (SweepOrder.swapAt r).trans left := by
  let height := heightAt slope offset
  have hEvent : ∀ᶠ t in 𝓝 c, ∀ i j, height c i < height c j → height t i < height t j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : height c i < height c j
    · have hCont (k : Fin (g + 2)) : Continuous fun t => height t k :=
        (continuous_const.mul continuous_id).add continuous_const
      exact ((hCont i).continuousAt.eventually_lt (hCont j).continuousAt h).mono fun _ ht _ => ht
    · exact Filter.Eventually.of_forall fun _ hlt => (h hlt).elim
  have hLeft : ∀ᶠ t in 𝓝[<] c, t < c ∧ ∀ i j, height c i < height c j → height t i < height t j := by
    filter_upwards [self_mem_nhdsWithin (s := Iio c) (a := c),
      nhdsWithin_le_nhds hEvent] with t ht hord
    exact ⟨ht, hord⟩
  have hRight : ∀ᶠ t in 𝓝[>] c, c < t ∧ ∀ i j, height c i < height c j → height t i < height t j := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi c) (a := c),
      nhdsWithin_le_nhds hEvent] with t ht hord
    exact ⟨ht, hord⟩
  obtain ⟨x, hx, hxOrder⟩ := hLeft.exists
  obtain ⟨y, hy, hyOrder⟩ := hRight.exists
  have hab : height x a < height x b := by
    have hProd := mul_pos (sub_pos.mpr hSlope) (sub_pos.mpr hx)
    dsimp [height, heightAt] at hCross ⊢
    linarith [hProd]
  have hba : height y b < height y a := by
    have hProd := mul_pos (sub_pos.mpr hSlope) (sub_pos.mpr hy)
    dsimp [height, heightAt] at hCross ⊢
    linarith [hProd]
  have claim (t : ℝ) (ht : ∀ i j, height c i < height c j → height t i < height t j)
      (habt : height t a ≠ height t b) : Function.Injective (height t) := by
    intro i j he
    by_contra hij
    rcases lt_trichotomy (height c i) (height c j) with hlt | hEq | hgt
    · exact (ht i j hlt).ne he
    · rcases hIsolated i j hij hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact habt he
      · exact habt he.symm
    · exact (ht j i hgt).ne he.symm
  obtain ⟨l, hl⟩ := exists_sorted_order (height x) (claim x hxOrder hab.ne)
  obtain ⟨u, hu⟩ := exists_sorted_order (height y) (claim y hyOrder hba.ne.symm)
  have hSame : ∀ i j, ¬ (i = a ∧ j = b) → ¬ (i = b ∧ j = a) →
      (height x i < height x j ↔ height y i < height y j) := by
    intro i j hij hji
    by_cases he : i = j
    · subst j
      simp
    · rcases lt_or_gt_of_ne (fun hz => (hIsolated i j he hz).elim hij hji) with hlt | hgt
      · exact iff_of_true (hxOrder i j hlt) (hyOrder i j hlt)
      · exact iff_of_false (not_lt_of_gt (hxOrder j i hgt)) (not_lt_of_gt (hyOrder j i hgt))
  obtain ⟨r, hra, hrb, hSwap⟩ :=
    order_changes_by_adjacent_swap _ _ l u hl hu a b hab hba hSame
  exact ⟨x, y, l, u, r, hx, hy, hl, hu, hra, hrb, hSwap⟩

private theorem comparison_constant_of_ne {f h : ℝ → ℝ} (hf : Continuous f)
    (hh : Continuous h) {x y : ℝ} (hxy : x ≤ y)
    (hNever : ∀ t, x ≤ t → t ≤ y → f t ≠ h t) :
    f x < h x ↔ f y < h y := by
  let difference (t : ℝ) := f t - h t
  have hCont : Continuous difference := hf.sub hh
  have hCross (hx : difference x ≤ 0) (hy : 0 ≤ difference y) : False := by
    obtain ⟨t, ht, htz⟩ := intermediate_value_Icc hxy hCont.continuousOn ⟨hx, hy⟩
    exact hNever t ht.1 ht.2 (sub_eq_zero.mp htz)
  have hCrossRev (hx : 0 ≤ difference x) (hy : difference y ≤ 0) : False := by
    obtain ⟨t, ht, htz⟩ := intermediate_value_Icc' hxy hCont.continuousOn ⟨hy, hx⟩
    exact hNever t ht.1 ht.2 (sub_eq_zero.mp htz)
  have hSign (t : ℝ) : f t < h t ↔ difference t < 0 := sub_neg.symm
  rw [hSign x, hSign y]
  exact ⟨fun hl => lt_of_not_ge fun hr => hCross hl.le hr,
    fun hr => lt_of_not_ge fun hl => hCrossRev hl hr.le⟩

private theorem continuous_heightAt {g : ℕ} (slope offset : Fin (g + 2) → ℝ)
    (i : Fin (g + 2)) : Continuous fun t => heightAt slope offset t i :=
  (continuous_const.mul continuous_id).add continuous_const

/-- Between two consecutive crossings the line order stays fixed.
The hypothesis rules out coincidences anywhere on the closed interval. -/
theorem comparisons_constant_between_crossings {g : ℕ}
    (slope offset : Fin (g + 2) → ℝ) {x y : ℝ} (hxy : x ≤ y)
    (hNoCross : ∀ t, x ≤ t → t ≤ y → Function.Injective (heightAt slope offset t)) :
    ∀ i j, heightAt slope offset x i < heightAt slope offset x j ↔
      heightAt slope offset y i < heightAt slope offset y j := by
  intro i j
  by_cases hij : i = j
  · subst j
    simp
  · exact comparison_constant_of_ne (continuous_heightAt slope offset i)
      (continuous_heightAt slope offset j) hxy (fun t hl hr he => hij (hNoCross t hl hr he))

/-- When a slice interval contains exactly one pair crossing, its two
endpoint orders differ by the corresponding adjacent swap. -/
theorem orders_swap_across_single_crossing {g : ℕ}
    (slope offset : Fin (g + 2) → ℝ) {x c y : ℝ}
    (hx : x < c) (hy : c < y) (a b : Fin (g + 2))
    (hSlope : slope b < slope a) (hCross : heightAt slope offset c a = heightAt slope offset c b)
    (hWindow : ∀ t, x ≤ t → t ≤ y → ∀ i j, i ≠ j →
      heightAt slope offset t i = heightAt slope offset t j →
      (i = a ∧ j = b) ∨ (i = b ∧ j = a))
    (left right : Equiv.Perm (Fin (g + 2)))
    (hLeft : StrictMono (heightAt slope offset x ∘ left))
    (hRight : StrictMono (heightAt slope offset y ∘ right)) :
    ∃ r : Fin (g + 1), left r.castSucc = a ∧ left r.succ = b ∧
      right = (SweepOrder.swapAt r).trans left := by
  have hab : heightAt slope offset x a < heightAt slope offset x b := by
    have hProd := mul_pos (sub_pos.mpr hSlope) (sub_pos.mpr hx)
    unfold heightAt at hCross ⊢
    linarith [hProd]
  have hba : heightAt slope offset y b < heightAt slope offset y a := by
    have hProd := mul_pos (sub_pos.mpr hSlope) (sub_pos.mpr hy)
    unfold heightAt at hCross ⊢
    linarith [hProd]
  apply order_changes_by_adjacent_swap _ _ left right hLeft hRight a b hab hba
  intro i j hij hji
  by_cases he : i = j
  · subst j
    simp
  · exact comparison_constant_of_ne (continuous_heightAt slope offset i)
      (continuous_heightAt slope offset j) (hx.le.trans hy.le)
      (fun t hl hr h => (hWindow t hl hr i j he h).elim hij hji)

/-- Far to the two sides, the slopes determine the orders in opposite
directions. These endpoint orders are the reversals used in the sweep. -/
theorem far_left_right_orders_reverse {g : ℕ} (slope offset : Fin (g + 2) → ℝ)
    (hSlope : Function.Injective slope) :
    ∃ (radius : ℝ) (order : Equiv.Perm (Fin (g + 2))),
      0 < radius ∧ StrictMono (slope ∘ order) ∧
      (∀ x ≤ -radius, StrictMono (fun i : Fin (g + 2) => heightAt slope offset x (order i.rev))) ∧
      (∀ x ≥ radius, StrictMono (heightAt slope offset x ∘ order)) := by
  let cutoff (p : Fin (g + 2) × Fin (g + 2)) :=
    (offset p.1 - offset p.2) / (slope p.2 - slope p.1)
  let radius := 1 + ∑ p, |cutoff p|
  have hCut (i j : Fin (g + 2)) : |cutoff (i, j)| < radius := by
    have hSingle : |cutoff (i, j)| ≤ ∑ p, |cutoff p| :=
      Finset.single_le_sum (f := fun p => |cutoff p|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ (i, j))
    dsimp [radius]
    linarith
  obtain ⟨order, hOrder⟩ := exists_sorted_order slope hSlope
  refine ⟨radius, order, by dsimp [radius]; positivity, hOrder, ?_, ?_⟩
  · intro t ht i j hij
    let a := order j.rev
    let b := order i.rev
    have hSlopeAB : slope a < slope b := hOrder (Fin.rev_lt_rev.mpr hij)
    have hLt : t < cutoff (a, b) := lt_of_le_of_lt ht (by
      have := hCut a b
      linarith [neg_abs_le (cutoff (a, b))])
    have h := (lt_div_iff₀ (sub_pos.mpr hSlopeAB)).mp hLt
    dsimp [cutoff] at h
    change heightAt slope offset t b < heightAt slope offset t a
    unfold heightAt
    linarith
  · intro t ht i j hij
    let a := order i
    let b := order j
    have hSlopeAB : slope a < slope b := hOrder hij
    have hLt : cutoff (a, b) < t := lt_of_lt_of_le
      ((le_abs_self (cutoff (a, b))).trans_lt (hCut a b)) ht
    have h := (div_lt_iff₀ (sub_pos.mpr hSlopeAB)).mp hLt
    dsimp [cutoff] at h
    change heightAt slope offset t a < heightAt slope offset t b
    unfold heightAt
    linarith

end SweepAdjacentSwap
