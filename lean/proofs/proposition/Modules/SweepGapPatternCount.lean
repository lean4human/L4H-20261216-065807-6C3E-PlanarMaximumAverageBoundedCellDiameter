import SweepOrder
import Mathlib.Data.Fintype.Sum

namespace SweepGapPatternCount

open SweepOrder

private theorem swap_lt_iff {g : ℕ} (rank : Fin (g + 1)) (p q : Fin (g + 2))
    (h₁ : ¬ (p = rank.castSucc ∧ q = rank.succ))
    (h₂ : ¬ (p = rank.succ ∧ q = rank.castSucc)) :
    swapAt rank p < swapAt rank q ↔ p < q := by
  by_cases hp : p = rank.castSucc <;> by_cases hp' : p = rank.succ <;>
    by_cases hq : q = rank.castSucc <;> by_cases hq' : q = rank.succ
  all_goals simp only [swapAt, Equiv.swap_apply_def, hp, hp', hq, hq', ite_true, ite_false]
  all_goals simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
    Nat.succ_ne_self, ite_false] at *
  all_goals omega

noncomputable def belowGap {g : ℕ} (order : Equiv.Perm (Fin (g + 2)))
    (cut : Fin (g + 1)) : Finset (Fin (g + 2)) :=
  Finset.univ.filter fun l => (order.symm l).val ≤ cut.val

theorem mem_belowGap {g : ℕ} {order : Equiv.Perm (Fin (g + 2))}
    {cut : Fin (g + 1)} {l : Fin (g + 2)} :
    l ∈ belowGap order cut ↔ (order.symm l).val ≤ cut.val := by
  simp [belowGap]

private theorem belowGap_eq_of_other_rank {m g : ℕ} (rank : Fin m → Fin (g + 1))
    (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
    (hStep : ∀ t, order t.succ = (swapAt (rank t)).trans (order t.castSucc))
    (t : Fin m) (cut : Fin (g + 1)) (hNe : rank t ≠ cut) :
    belowGap (order t.succ) cut = belowGap (order t.castSucc) cut := by
  ext l
  simp only [mem_belowGap, hStep t]
  change ((swapAt (rank t)).symm ((order t.castSucc).symm l)).val ≤ cut.val ↔ _
  have hSwap : (swapAt (rank t)).symm = swapAt (rank t) := by simp [swapAt]
  rw [hSwap]
  exact swap_preserves_other_gap hNe _

theorem belowGap_injective {g : ℕ} (order : Equiv.Perm (Fin (g + 2))) :
    Function.Injective (belowGap order) := by
  intro a b hEq
  apply Fin.ext
  have ha : order a.castSucc ∈ belowGap order a := by simp [mem_belowGap]
  have hb : order b.castSucc ∈ belowGap order b := by simp [mem_belowGap]
  rw [hEq, mem_belowGap, Equiv.symm_apply_apply] at ha
  rw [← hEq, mem_belowGap, Equiv.symm_apply_apply] at hb
  exact Nat.le_antisymm ha hb

/-- Once the two lines exchange places at a gap, the new set of lines
below it could not have appeared in any earlier slice. -/
theorem new_belowGap {m g : ℕ} (rank : Fin m → Fin (g + 1))
    (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
    (hStep : ∀ t, order t.succ = (swapAt (rank t)).trans (order t.castSucc))
    (hUnique : Function.Injective (crossingLabels rank order))
    (t : Fin m) (s : Fin (m + 1)) (hs : s.val ≤ t.val) (cut : Fin (g + 1)) :
    belowGap (order t.succ) (rank t) ≠ belowGap (order s) cut := by
  classical
  let x := order t.castSucc (rank t).castSucc
  let y := order t.castSucc (rank t).succ
  let ahead (u : Fin (m + 1)) : Prop := (order u).symm x < (order u).symm y
  have hAheadFixed (u : Fin m) (hu : u.val < t.val) : ahead u.succ = ahead u.castSucc := by
    have hNe : crossingLabels rank order u ≠ crossingLabels rank order t :=
      fun h => (Nat.ne_of_lt hu) (congrArg Fin.val (hUnique h))
    let p := (order u.castSucc).symm x
    let q := (order u.castSucc).symm y
    have h₁ : ¬ (p = (rank u).castSucc ∧ q = (rank u).succ) := by
      rintro ⟨hp,hq⟩
      have hx : x = order u.castSucc (rank u).castSucc :=
        ((order u.castSucc).apply_symm_apply x).symm.trans (congrArg (order u.castSucc) hp)
      have hy : y = order u.castSucc (rank u).succ :=
        ((order u.castSucc).apply_symm_apply y).symm.trans (congrArg (order u.castSucc) hq)
      apply hNe
      change {order u.castSucc (rank u).castSucc, order u.castSucc (rank u).succ} = {x,y}
      rw [← hx, ← hy]
    have h₂ : ¬ (p = (rank u).succ ∧ q = (rank u).castSucc) := by
      rintro ⟨hp,hq⟩
      have hx : x = order u.castSucc (rank u).succ :=
        ((order u.castSucc).apply_symm_apply x).symm.trans (congrArg (order u.castSucc) hp)
      have hy : y = order u.castSucc (rank u).castSucc :=
        ((order u.castSucc).apply_symm_apply y).symm.trans (congrArg (order u.castSucc) hq)
      apply hNe
      change {order u.castSucc (rank u).castSucc, order u.castSucc (rank u).succ} = {x,y}
      rw [← hx, ← hy, Finset.pair_comm]
    apply propext
    unfold ahead
    rw [hStep u]
    change (swapAt (rank u)).symm p < (swapAt (rank u)).symm q ↔ p < q
    have hSwap : (swapAt (rank u)).symm = swapAt (rank u) := by simp [swapAt]
    rw [hSwap]
    exact swap_lt_iff _ p q h₁ h₂
  have hBefore : ahead t.castSucc := by
    simp only [ahead, x, y, Equiv.symm_apply_apply, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    omega
  have hBeforeS : ahead s := by
    have hEq : ahead t.castSucc = ahead s :=
      eq_of_no_change_between ahead s t.castSucc hs (fun u _ hu => hAheadFixed u hu)
    rwa [← hEq]
  have hx : x ∉ belowGap (order t.succ) (rank t) := by
    have hX : order t.succ (rank t).succ = x := by
      rw [hStep t]
      simp [x, swapAt]
    rw [mem_belowGap, ← hX, Equiv.symm_apply_apply]
    simp
  have hy : y ∈ belowGap (order t.succ) (rank t) := by
    have hY : order t.succ (rank t).castSucc = y := by
      rw [hStep t]
      simp [y, swapAt]
    rw [mem_belowGap, ← hY, Equiv.symm_apply_apply]
    simp
  intro hEq
  rw [hEq, mem_belowGap] at hx hy
  have hPos : ((order s).symm x).val < ((order s).symm y).val := hBeforeS
  exact hx (hPos.le.trans hy)

/-- The initial interior gaps and the one newly formed gap per crossing
give every interior gap pattern, exactly once. -/
theorem card_belowGap_patterns {m g : ℕ} (rank : Fin m → Fin (g + 1))
    (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
    (hStep : ∀ t, order t.succ = (swapAt (rank t)).trans (order t.castSucc))
    (hUnique : Function.Injective (crossingLabels rank order)) :
    (Set.range (fun p : Fin (m + 1) × Fin (g + 1) => belowGap (order p.1) p.2)).ncard =
      (g + 1) + m := by
  classical
  let new : Fin (g + 1) ⊕ Fin m → Finset (Fin (g + 2)) :=
    Sum.elim (belowGap (order 0)) (fun t => belowGap (order t.succ) (rank t))
  have hInject : Function.Injective new := by
    intro a b h
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (belowGap_injective _ h)
    · exact (new_belowGap rank order hStep hUnique b 0 (Nat.zero_le _) a h.symm).elim
    · exact (new_belowGap rank order hStep hUnique a 0 (Nat.zero_le _) b h).elim
    · rcases lt_trichotomy a.val b.val with hab | hab | hab
      · exact (new_belowGap rank order hStep hUnique b a.succ hab (rank a) h.symm).elim
      · exact congrArg Sum.inr (Fin.ext hab)
      · exact (new_belowGap rank order hStep hUnique a b.succ hab (rank b) h).elim
  have hRange : Set.range new =
      Set.range (fun p : Fin (m + 1) × Fin (g + 1) => belowGap (order p.1) p.2) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨a,rfl⟩
      rcases a with cut | t
      · exact ⟨(0,cut),rfl⟩
      · exact ⟨(t.succ,rank t),rfl⟩
    · rintro _ ⟨⟨t,cut⟩,rfl⟩
      induction t using Fin.induction with
      | zero => exact ⟨Sum.inl cut,rfl⟩
      | succ u ih =>
        by_cases he : rank u = cut
        · exact ⟨Sum.inr u,by simp [new, he]⟩
        · change belowGap (order u.succ) cut ∈ Set.range new
          rw [belowGap_eq_of_other_rank rank order hStep u cut he]
          exact ih
  rw [← hRange, Set.ncard_range_of_injective hInject, Nat.card_eq_fintype_card, Fintype.card_sum]
  simp

end SweepGapPatternCount
