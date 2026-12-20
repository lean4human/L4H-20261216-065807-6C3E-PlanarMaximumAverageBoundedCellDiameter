import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace SweepIncidenceCount

/-- In the crossing sequence the letter at an event is the gap where the
two nearby lines exchange their order. -/
def eventsAt {m g : ℕ} (rank : Fin m → Fin (g + 1)) (i : Fin (g + 1)) :
    Finset (Fin m) :=
  Finset.univ.filter fun t => rank t = i

theorem eventsAt_nonempty {m g : ℕ} {rank : Fin m → Fin (g + 1)}
    (hRank : Function.Surjective rank) (i : Fin (g + 1)) :
    (eventsAt rank i).Nonempty := by
  obtain ⟨t, ht⟩ := hRank i
  exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩

/-- A boundary change of gap i is an event t at one of the adjacent ranks.
The comparison determines whether t precedes the first closing crossing
on the left or follows the last opening crossing on the right. -/
def incidences {m g : ℕ} (rank : Fin m → Fin (g + 1))
    (anchor : Fin (g + 1) → Fin m) (r : Fin m → Fin m → Prop) [DecidableRel r] :
    Finset (Fin (g + 1) × Fin m) :=
  Finset.univ.filter fun p =>
    ((rank p.2).val + 1 = p.1.val ∨ p.1.val + 1 = (rank p.2).val) ∧
      r p.2 (anchor p.1)

/-- The earlier crossing from each adjacent pair contributes its own
incidence. The same argument in reverse time uses the later crossing. -/
private theorem card_incidences_ge {m g : ℕ} (rank : Fin m → Fin (g + 1))
    (anchor : Fin (g + 1) → Fin m) (hAnchor : ∀ i, rank (anchor i) = i)
    (r : Fin m → Fin m → Prop) [DecidableRel r]
    (hCompare : ∀ a b, a ≠ b → r a b ∨ r b a) :
    g ≤ (incidences rank anchor r).card := by
  let chooseIncidence (i : Fin g) : Fin (g + 1) × Fin m :=
    if r (anchor i.castSucc) (anchor i.succ) then (i.succ, anchor i.castSucc)
    else (i.castSucc, anchor i.succ)
  have hInjective : Function.Injective chooseIncidence := by
    have recover (i : Fin g) :
        min (chooseIncidence i).1.val (rank (chooseIncidence i).2).val = i.val := by
      unfold chooseIncidence
      split <;> simp [hAnchor]
    intro i j he
    apply Fin.ext
    rw [← recover i, ← recover j, he]
  have hMaps : Set.MapsTo chooseIncidence
      (Finset.univ : Finset (Fin g)) (incidences rank anchor r) := by
    intro i _
    have hDistinct : anchor i.castSucc ≠ anchor i.succ := by
      intro he
      have h := congrArg Fin.val ((hAnchor i.castSucc).symm.trans
        ((congrArg rank he).trans (hAnchor i.succ)))
      simp at h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold chooseIncidence
    by_cases h : r (anchor i.castSucc) (anchor i.succ)
    · simp [h, hAnchor]
    · have hRev := (hCompare _ _ hDistinct).resolve_left h
      simp [h, hAnchor, hRev]
  simpa using Finset.card_le_card_of_injOn chooseIncidence hMaps hInjective.injOn

def leftIncidences {m g : ℕ} (rank : Fin m → Fin (g + 1))
    (hRank : Function.Surjective rank) :
    Finset (Fin (g + 1) × Fin m) :=
  incidences rank (fun i => (eventsAt rank i).min' (eventsAt_nonempty hRank i)) (· < ·)

def rightIncidences {m g : ℕ} (rank : Fin m → Fin (g + 1))
    (hRank : Function.Surjective rank) :
    Finset (Fin (g + 1) × Fin m) :=
  incidences rank (fun i => (eventsAt rank i).max' (eventsAt_nonempty hRank i)) (· > ·)

theorem leftIncidences_card_ge {m g : ℕ} (rank : Fin m → Fin (g + 1))
    (hRank : Function.Surjective rank) : g ≤ (leftIncidences rank hRank).card := by
  unfold leftIncidences
  refine card_incidences_ge rank _ (fun i => ?_) (· < ·) (fun a b h => lt_or_gt_of_ne h)
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (eventsAt_nonempty hRank i))).2

theorem rightIncidences_card_ge {m g : ℕ} (rank : Fin m → Fin (g + 1))
    (hRank : Function.Surjective rank) : g ≤ (rightIncidences rank hRank).card := by
  unfold rightIncidences
  refine card_incidences_ge rank _ (fun i => ?_) (· > ·)
    (fun a b h => (lt_or_gt_of_ne h).symm)
  exact (Finset.mem_filter.mp (Finset.max'_mem _ (eventsAt_nonempty hRank i))).2

/-- Each sweep with n−1 crossing ranks accounts for 2(n−2) incidences
away from its top and bottom cells. -/
theorem two_sides_card_ge {m g : ℕ} (rank : Fin m → Fin (g + 1))
    (hRank : Function.Surjective rank) :
    2 * g ≤ (leftIncidences rank hRank).card + (rightIncidences rank hRank).card := by
  have hl := leftIncidences_card_ge rank hRank
  have hr := rightIncidences_card_ge rank hRank
  omega

/-- If one orientation gives a positive top-plus-bottom count, one of the
opposite sectors must together have at least two incidences. -/
theorem exists_opposite_pair_with_two {n : ℕ} (hn : 4 ≤ n)
    (pairWeight : Fin n → ℕ) (hFirst : 2 * (n - 2) + 1 ≤ ∑ i, pairWeight i) :
    ∃ i, 2 ≤ pairWeight i := by
  by_contra! h
  have hSum : (∑ i, pairWeight i) ≤ ∑ _ : Fin n, 1 :=
    Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (h i)
  simp at hSum
  omega

/-- Combine the first orientation with a second orientation chosen from
the opposite-sector pairs. The incidence accounting hypotheses express
the geometric identification of each left and right incidence with a
distinct finite external edge outside the two envelope cells. -/
theorem exterior_edges_ge_of_sweeps {g m : ℕ} (hg : 2 ≤ g)
    (firstRank : Fin m → Fin (g + 1)) (hFirstRank : Function.Surjective firstRank)
    (pairWeight : Fin (g + 2) → ℕ) (topBottom : Fin (g + 2))
    (hEnvelope : 1 ≤ pairWeight topBottom)
    (hFirst : (leftIncidences firstRank hFirstRank).card +
      (rightIncidences firstRank hFirstRank).card + pairWeight topBottom ≤ ∑ i, pairWeight i)
    (hRotate : ∀ i : Fin (g + 2), ∃ (size : ℕ) (rank : Fin size → Fin (g + 1))
      (hRank : Function.Surjective rank),
      (leftIncidences rank hRank).card + (rightIncidences rank hRank).card + pairWeight i ≤
        ∑ j, pairWeight j) :
    2 * (g + 1) ≤ ∑ i, pairWeight i := by
  have hFirstSides := two_sides_card_ge firstRank hFirstRank
  have hTotal : 2 * (g + 2 - 2) + 1 ≤ ∑ i, pairWeight i := by omega
  obtain ⟨i, hi⟩ := exists_opposite_pair_with_two (by omega) pairWeight hTotal
  obtain ⟨_, rank, hRank, hSecond⟩ := hRotate i
  have hSecondSides := two_sides_card_ge rank hRank
  omega

end SweepIncidenceCount
