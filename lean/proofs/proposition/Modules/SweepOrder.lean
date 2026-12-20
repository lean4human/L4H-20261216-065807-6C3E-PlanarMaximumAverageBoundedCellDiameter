import SweepIncidenceCount
import Mathlib.Data.Fin.Rev
import Mathlib.Logic.Equiv.Basic

namespace SweepOrder

def swapAt {g : ℕ} (rank : Fin (g + 1)) : Equiv.Perm (Fin (g + 2)) :=
  Equiv.swap rank.castSucc rank.succ

theorem swap_preserves_other_gap {g : ℕ}
    {rank cut : Fin (g + 1)} (hr : rank ≠ cut) (p : Fin (g + 2)) :
    (swapAt rank p).val ≤ cut.val ↔ p.val ≤ cut.val := by
  have hne : rank.val ≠ cut.val := fun h => hr (Fin.ext h)
  unfold swapAt
  rw [Equiv.swap_apply_def]
  split
  · next h =>
    rw [h]
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  · split
    · next h =>
      rw [h]
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    · rfl

/-- If each crossing exchanges adjacent positions and the final order
reverses the initial order, every gap occurs as a crossing rank. -/
theorem rank_surjective_of_reversal {m g : ℕ} (rank : Fin m → Fin (g + 1))
    (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
    (hStep : ∀ t, order t.succ = (swapAt (rank t)).trans (order t.castSucc))
    (hRev : ∀ p, order (Fin.last m) p = order 0 p.rev) :
    Function.Surjective rank := by
  intro cut
  by_contra! hMissing
  let label := order 0 0
  have hInitial : (order 0).symm label = 0 := (order 0).symm_apply_apply 0
  have hInvariant (t : Fin (m + 1)) : ((order t).symm label).val ≤ cut.val := by
    induction t using Fin.induction with
    | zero =>
      rw [hInitial]
      exact Nat.zero_le _
    | succ t ih =>
      rw [hStep t]
      change ((swapAt (rank t)).symm ((order t.castSucc).symm label)).val ≤ cut.val
      have hSwap : (swapAt (rank t)).symm = swapAt (rank t) := by simp [swapAt]
      rw [hSwap]
      exact (swap_preserves_other_gap (hMissing t) _).mpr ih
  have hFinal : (order (Fin.last m)).symm label = Fin.last (g + 1) := by
    apply (order (Fin.last m)).injective
    rw [Equiv.apply_symm_apply, hRev]
    simp [label]
  have h := hInvariant (Fin.last m)
  rw [hFinal] at h
  have hCut := cut.isLt
  simp only [Fin.val_last] at h
  omega

/-- The set of labels below a gap is unchanged through a prefix in
which no crossing occurs at that gap. -/
theorem labels_below_gap_constant_before_crossing {m g : ℕ}
    (rank : Fin m → Fin (g + 1))
    (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
    (hStep : ∀ t, order t.succ = (swapAt (rank t)).trans (order t.castSucc))
    (cut : Fin (g + 1)) (label : Fin (g + 2)) (t : Fin (m + 1))
    (hBefore : ∀ u : Fin m, u.val < t.val → rank u ≠ cut) :
    ((order t).symm label).val ≤ cut.val ↔ ((order 0).symm label).val ≤ cut.val := by
  induction t using Fin.induction with
  | zero => rfl
  | succ u ih =>
    have hStepBefore := hBefore u (Nat.lt_succ_self _)
    have hPrev (v : Fin m) (hv : v.val < u.castSucc.val) : rank v ≠ cut :=
      hBefore v (hv.trans (Nat.lt_succ_self _))
    rw [hStep u]
    change ((swapAt (rank u)).symm ((order u.castSucc).symm label)).val ≤ cut.val ↔ _
    have hSwap : (swapAt (rank u)).symm = swapAt (rank u) := by simp [swapAt]
    rw [hSwap]
    exact (swap_preserves_other_gap hStepBefore _).trans (ih hPrev)

/-- With adjacent swaps and reversal, the combinatorial contribution of
the gap cells is unconditional for that crossing sequence. -/
theorem two_sides_card_ge_of_reversal {m g : ℕ} (rank : Fin m → Fin (g + 1))
    (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
    (hStep : ∀ t, order t.succ = (swapAt (rank t)).trans (order t.castSucc))
    (hRev : ∀ p, order (Fin.last m) p = order 0 p.rev) :
    let hRank := rank_surjective_of_reversal rank order hStep hRev
    2 * g ≤ (SweepIncidenceCount.leftIncidences rank hRank).card +
      (SweepIncidenceCount.rightIncidences rank hRank).card :=
  SweepIncidenceCount.two_sides_card_ge rank (rank_surjective_of_reversal rank order hStep hRev)

/-- The two line labels that meet at the given crossing. -/
def crossingLabels {m g : ℕ} (rank : Fin m → Fin (g + 1))
    (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2))) (t : Fin m) :
    Finset (Fin (g + 2)) :=
  {order t.castSucc (rank t).castSucc, order t.castSucc (rank t).succ}

theorem eq_of_no_change_between {m : ℕ} {α : Type*}
    (value : Fin (m + 1) → α) (lo hi : Fin (m + 1)) (hLe : lo ≤ hi)
    (hFixed : ∀ t : Fin m, lo.val ≤ t.val → t.val < hi.val →
      value t.succ = value t.castSucc) : value hi = value lo := by
  induction hi using Fin.induction with
  | zero =>
    have hZero : lo = 0 := Fin.ext (Nat.eq_zero_of_le_zero hLe)
    rw [hZero]
  | succ t ih =>
    by_cases h : lo ≤ t.castSucc
    · rw [hFixed t h (Nat.lt_succ_self _)]
      exact ih h (fun i hil hih => hFixed i hil (hih.trans (Nat.lt_succ_self _)))
    · have hLo : lo = t.succ := by
        apply Fin.ext
        change lo.val ≤ t.val + 1 at hLe
        change ¬ lo.val ≤ t.val at h
        simp only [Fin.val_succ]
        omega
      rw [hLo]

private theorem values_at_single_change {m : ℕ} {α : Type*}
    (value : Fin (m + 1) → α) (event : Fin m)
    (hFixed : ∀ t : Fin m, t ≠ event → value t.succ = value t.castSucc) :
    value event.castSucc = value 0 ∧ value event.succ = value (Fin.last m) := by
  refine ⟨eq_of_no_change_between value 0 event.castSucc (Fin.zero_le _) ?_, ?_⟩
  · intro t _ ht
    exact hFixed t (fun he => by subst t; exact (Nat.lt_irrefl _) ht)
  · symm
    apply eq_of_no_change_between value event.succ (Fin.last m) (Fin.le_last _)
    intro t ht _
    exact hFixed t (fun he => by subst t; exact (Nat.not_succ_le_self _) ht)

private theorem event_of_card_one {m g : ℕ} (rank : Fin m → Fin (g + 1))
    (r : Fin (g + 1)) (hCard : (SweepIncidenceCount.eventsAt rank r).card = 1) :
    ∃ t, rank t = r ∧ ∀ s, rank s = r → s = t := by
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hCard
  have tAt : t ∈ SweepIncidenceCount.eventsAt rank r := by simp [ht]
  refine ⟨t, (Finset.mem_filter.mp tAt).2, fun s hs => ?_⟩
  have hMem : s ∈ SweepIncidenceCount.eventsAt rank r :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
  simpa [ht] using hMem

/-- The top and bottom envelope ranks together occur at least three
times. Two singleton ranks would exchange the same original extreme
lines twice, contrary to injectivity of the unordered crossing labels. -/
theorem envelope_changes_ge_three {m g : ℕ} (hg : 0 < g)
    (rank : Fin m → Fin (g + 1))
    (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
    (hStep : ∀ t, order t.succ = (swapAt (rank t)).trans (order t.castSucc))
    (hRev : ∀ p, order (Fin.last m) p = order 0 p.rev)
    (hOnce : Function.Injective (crossingLabels rank order)) :
    3 ≤ (SweepIncidenceCount.eventsAt rank 0).card +
      (SweepIncidenceCount.eventsAt rank (Fin.last g)).card := by
  let first : Fin (g + 2) := 0
  let last : Fin (g + 2) := Fin.last (g + 1)
  have hRank := rank_surjective_of_reversal rank order hStep hRev
  have hPositive (r : Fin (g + 1)) : 0 < (SweepIncidenceCount.eventsAt rank r).card := by
    obtain ⟨t, ht⟩ := hRank r
    exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  have hBottom := hPositive 0
  have hTop := hPositive (Fin.last g)
  by_contra! hTooFew
  have hOneBottom : (SweepIncidenceCount.eventsAt rank 0).card = 1 := by omega
  have hOneTop : (SweepIncidenceCount.eventsAt rank (Fin.last g)).card = 1 := by omega
  obtain ⟨u, hu, huUniq⟩ := event_of_card_one rank 0 hOneBottom
  obtain ⟨v, hv, hvUniq⟩ := event_of_card_one rank (Fin.last g) hOneTop
  have hBottomAt (t : Fin m) (ht : t ≠ u) :
      order t.succ first = order t.castSucc first := by
    have hRankNe : rank t ≠ 0 := fun h => ht (huUniq t h)
    rw [hStep t]
    change order t.castSucc (swapAt (rank t) first) = _
    have hLeft : first ≠ (rank t).castSucc := by
      intro he
      apply hRankNe
      apply Fin.ext
      exact (congrArg Fin.val he).symm
    have hRight : first ≠ (rank t).succ := by
      intro he
      have hVal := congrArg Fin.val he
      simp [first] at hVal
    rw [swapAt, Equiv.swap_apply_of_ne_of_ne hLeft hRight]
  have hTopAt (t : Fin m) (ht : t ≠ v) :
      order t.succ last = order t.castSucc last := by
    have hRankNe : rank t ≠ Fin.last g := fun h => ht (hvUniq t h)
    rw [hStep t]
    change order t.castSucc (swapAt (rank t) last) = _
    have hLeft : last ≠ (rank t).castSucc := by
      intro he
      have hVal := congrArg Fin.val he
      have hBound := (rank t).isLt
      simp [last] at hVal
      omega
    have hRight : last ≠ (rank t).succ := by
      intro he
      apply hRankNe
      apply Fin.ext
      have hVal := congrArg Fin.val he
      simp [last] at hVal ⊢
      omega
    rw [swapAt, Equiv.swap_apply_of_ne_of_ne hLeft hRight]
  obtain ⟨huBefore, huAfter⟩ := values_at_single_change (fun t => order t first) u hBottomAt
  obtain ⟨hvBefore, hvAfter⟩ := values_at_single_change (fun t => order t last) v hTopAt
  have huFirst : (rank u).castSucc = first := by rw [hu]; rfl
  have hvLast : (rank v).succ = last := by rw [hv]; exact Fin.succ_last _
  have huOther : order u.castSucc (rank u).succ = order u.succ first := by
    rw [hStep u]
    change _ = order u.castSucc (swapAt (rank u) first)
    rw [← huFirst, swapAt, Equiv.swap_apply_left]
  have hvOther : order v.castSucc (rank v).castSucc = order v.succ last := by
    rw [hStep v]
    change _ = order v.castSucc (swapAt (rank v) last)
    rw [← hvLast, swapAt, Equiv.swap_apply_right]
  have he : crossingLabels rank order u = crossingLabels rank order v := by
    unfold crossingLabels
    rw [huOther, hvOther, huFirst, hvLast, huBefore, huAfter, hvBefore, hvAfter, hRev, hRev]
    simp [first, last]
  have hRanks : (0 : Fin (g + 1)) = Fin.last g := hu.symm.trans ((congrArg rank (hOnce he)).trans hv)
  have hValue := congrArg Fin.val hRanks
  simp at hValue
  omega

open SweepIncidenceCount in
/-- The two-sweep bound with the first envelope contribution justified
by the crossing sequence. Geometric accounting supplies the edge
counts and the eligible second orientation for each opposite pair. -/
theorem exterior_edges_ge_of_ordered_sweeps {m g : ℕ} (hg : 2 ≤ g)
    (rank : Fin m → Fin (g + 1))
    (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
    (hStep : ∀ t, order t.succ = (swapAt (rank t)).trans (order t.castSucc))
    (hRev : ∀ p, order (Fin.last m) p = order 0 p.rev)
    (hOnce : Function.Injective (crossingLabels rank order))
    (pairWeight : Fin (g + 2) → ℕ) (topBottom : Fin (g + 2))
    (hEnvelope : (eventsAt rank 0).card + (eventsAt rank (Fin.last g)).card - 2 ≤
      pairWeight topBottom)
    (hFirst : let hRank := rank_surjective_of_reversal rank order hStep hRev
      (leftIncidences rank hRank).card + (rightIncidences rank hRank).card +
        pairWeight topBottom ≤ ∑ i, pairWeight i)
    (hRotate : ∀ i : Fin (g + 2), ∃ (size : ℕ) (secondRank : Fin size → Fin (g + 1))
      (hRank : Function.Surjective secondRank),
      (leftIncidences secondRank hRank).card + (rightIncidences secondRank hRank).card +
        pairWeight i ≤ ∑ j, pairWeight j) :
    2 * (g + 1) ≤ ∑ i, pairWeight i := by
  have hChanges := envelope_changes_ge_three (by omega) rank order hStep hRev hOnce
  have hNonempty : 1 ≤ pairWeight topBottom := by omega
  exact exterior_edges_ge_of_sweeps hg rank
    (rank_surjective_of_reversal rank order hStep hRev) pairWeight topBottom hNonempty hFirst hRotate

end SweepOrder
