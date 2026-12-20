import SweepOrder
import Mathlib.Data.Finset.Max

namespace SweepBoundaryCrossings

open SweepOrder

def touches {g : ℕ} (position : Fin (g + 2)) (rank : Fin (g + 1)) : Prop :=
  position = rank.castSucc ∨ position = rank.succ

private theorem mem_crossingLabels_iff {m g : ℕ}
    (rank : Fin m → Fin (g + 1)) (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
    (position : Fin (g + 2)) (event : Fin m) :
    order event.castSucc position ∈ crossingLabels rank order event ↔
      touches position (rank event) := by
  simp [crossingLabels, touches]

private theorem unchanged_at_other_position {m g : ℕ}
    (rank : Fin m → Fin (g + 1)) (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
    (hStep : ∀ t, order t.succ = (swapAt (rank t)).trans (order t.castSucc))
    (position : Fin (g + 2)) (event : Fin m) (hNoTouch : ¬ touches position (rank event)) :
    order event.succ position = order event.castSucc position := by
  rw [hStep event]
  change order event.castSucc (swapAt (rank event) position) = _
  rw [swapAt, Equiv.swap_apply_of_ne_of_ne
    (fun h => hNoTouch (Or.inl h)) (fun h => hNoTouch (Or.inr h))]

private theorem after_event_mem_crossingLabels {m g : ℕ}
    (rank : Fin m → Fin (g + 1)) (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
    (hStep : ∀ t, order t.succ = (swapAt (rank t)).trans (order t.castSucc))
    (position : Fin (g + 2)) (event : Fin m) (hTouch : touches position (rank event)) :
    order event.succ position ∈ crossingLabels rank order event := by
  rw [hStep event]
  change order event.castSucc (swapAt (rank event) position) ∈ crossingLabels rank order event
  rw [mem_crossingLabels_iff, swapAt]
  rcases hTouch with rfl | rfl
  · rw [Equiv.swap_apply_left]
    exact Or.inr rfl
  · rw [Equiv.swap_apply_right]
    exact Or.inl rfl

/-- Two crossings touching a position give consecutive crossings on the
line occupying that position immediately after the first one. -/
theorem next_crossing_at_position {m g : ℕ}
    (rank : Fin m → Fin (g + 1)) (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
    (hStep : ∀ t, order t.succ = (swapAt (rank t)).trans (order t.castSucc))
    (position : Fin (g + 2)) (start close : Fin m) (hBefore : start < close)
    (hStart : touches position (rank start)) (hEnd : touches position (rank close)) :
    ∃ endpoint : Fin m,
      let line := order start.succ position
      start < endpoint ∧ endpoint ≤ close ∧
      line ∈ crossingLabels rank order start ∧ line ∈ crossingLabels rank order endpoint ∧
      (∀ k : Fin (m + 1), start.val < k.val → k.val ≤ endpoint.val → order k position = line) ∧
      ∀ t : Fin m, start < t → t < endpoint → line ∉ crossingLabels rank order t := by
  classical
  let candidates := Finset.univ.filter fun t => start < t ∧ touches position (rank t)
  have hc : close ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBefore, hEnd⟩
  let endpoint := candidates.min' ⟨close, hc⟩
  have he : endpoint ∈ candidates := Finset.min'_mem _ _
  have hEndpoint := (Finset.mem_filter.mp he).2
  have hLe : endpoint ≤ close := Finset.min'_le _ _ hc
  have hNoTouch (t : Fin m) (h₁ : start < t) (h₂ : t < endpoint) :
      ¬ touches position (rank t) := by
    intro h
    have hm : t ∈ candidates := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁, h⟩
    exact (not_le_of_gt h₂) (Finset.min'_le _ _ hm)
  let line := order start.succ position
  have hLine (k : Fin (m + 1)) (h₁ : start.val < k.val) (h₂ : k.val ≤ endpoint.val) :
      order k position = line := by
    apply eq_of_no_change_between (fun k => order k position) start.succ k
      (Nat.succ_le_of_lt h₁)
    intro t ht ht'
    have htFin : t < endpoint := (show t.val < endpoint.val from ht'.trans_le h₂)
    exact unchanged_at_other_position rank order hStep position t
      (hNoTouch t ht htFin)
  have hAtEnd : order endpoint.castSucc position = line :=
    hLine endpoint.castSucc hEndpoint.1 le_rfl
  refine ⟨endpoint, hEndpoint.1, hLe,
    after_event_mem_crossingLabels rank order hStep position start hStart, ?_, hLine, ?_⟩
  · change line ∈ crossingLabels rank order endpoint
    rw [← hAtEnd]
    exact (mem_crossingLabels_iff rank order position endpoint).mpr hEndpoint.2
  · intro t h₁ h₂ hm
    have heq := hLine t.castSucc h₁ h₂.le
    change line ∈ crossingLabels rank order t at hm
    rw [← heq] at hm
    exact hNoTouch t h₁ h₂ ((mem_crossingLabels_iff rank order position t).mp hm)

/-- A boundary line introduced by a neighboring crossing remains in
the same position until its next crossing. The gap-closing crossing
bounds the search for that next event. -/
theorem left_boundary_has_next_crossing {m g : ℕ}
    (rank : Fin m → Fin (g + 1)) (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
    (hStep : ∀ t, order t.succ = (swapAt (rank t)).trans (order t.castSucc))
    (cut : Fin (g + 1)) (start close : Fin m) (hBefore : start < close)
    (hNeighbor : (rank start).val + 1 = cut.val ∨ cut.val + 1 = (rank start).val)
    (hClose : rank close = cut) :
    ∃ (endpoint : Fin m) (position line : Fin (g + 2)),
      start < endpoint ∧ endpoint ≤ close ∧ (position = cut.castSucc ∨ position = cut.succ) ∧
      ((rank start).val + 1 = cut.val ∧ line = order start.succ (rank start).succ ∨
        cut.val + 1 = (rank start).val ∧ line = order start.succ (rank start).castSucc) ∧
      line ∈ crossingLabels rank order start ∧ line ∈ crossingLabels rank order endpoint ∧
      (∀ k : Fin (m + 1), start.val < k.val → k.val ≤ endpoint.val → order k position = line) ∧
      ∀ t : Fin m, start < t → t < endpoint → line ∉ crossingLabels rank order t := by
  classical
  have hPos : ∃ position : Fin (g + 2), (position = cut.castSucc ∨ position = cut.succ) ∧
      (((rank start).val + 1 = cut.val ∧ position = (rank start).succ) ∨
        (cut.val + 1 = (rank start).val ∧ position = (rank start).castSucc)) ∧
      touches position (rank start) ∧ touches position (rank close) := by
    rcases hNeighbor with hLeft | hRight
    · have h : cut.castSucc = (rank start).succ := Fin.ext hLeft.symm
      refine ⟨cut.castSucc, Or.inl rfl, Or.inl ⟨hLeft, h⟩, Or.inr h, ?_⟩
      exact Or.inl (by rw [hClose])
    · have h : cut.succ = (rank start).castSucc := Fin.ext hRight
      refine ⟨cut.succ, Or.inr rfl, Or.inr ⟨hRight, h⟩, Or.inl h, ?_⟩
      exact Or.inr (by rw [hClose])
  obtain ⟨position, hSide, hWhich, hStart, hEnd⟩ := hPos
  obtain ⟨endpoint, hLt, hLe, hStartLine, hEndLine, hLine, hNoLine⟩ :=
    next_crossing_at_position rank order hStep position start close hBefore hStart hEnd
  let line := order start.succ position
  have hWhichLine : (rank start).val + 1 = cut.val ∧ line = order start.succ (rank start).succ ∨
      cut.val + 1 = (rank start).val ∧ line = order start.succ (rank start).castSucc := by
    rcases hWhich with ⟨hc, hp⟩ | ⟨hc, hp⟩
    · exact Or.inl ⟨hc, congrArg (order start.succ) hp⟩
    · exact Or.inr ⟨hc, congrArg (order start.succ) hp⟩
  exact ⟨endpoint, position, line, hLt, hLe, hSide, hWhichLine, hStartLine, hEndLine, hLine, hNoLine⟩

end SweepBoundaryCrossings
