import SweepEnvelopeEdges
import Mathlib.Data.Fintype.Sum

namespace SweepBothCounts

open SweepDirections SweepAdjacentSwap SweepOrder SweepGapSigns SweepIncidenceCount SweepLeftCount
open SweepEnvelopeEdges

private theorem opposite_end_gap_signs_distinct {g m : ℕ}
    (a : Forms605 2 (g + 2)) (d : E605 2) (hDir : ∀ j, a j d ≠ 0)
    (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
    (hRev : ∀ i, order (Fin.last m) i = order 0 i.rev) (i j : Fin (g + 1)) :
    gapSigns a d (order 0) i ≠ gapSigns a d (order (Fin.last m)) j := by
  let bottom := order 0 0
  have hLeft : (order 0).symm bottom = 0 := (order 0).symm_apply_apply 0
  have hRight : (order (Fin.last m)).symm bottom = Fin.last (g + 1) := by
    apply (order (Fin.last m)).injective
    rw [Equiv.apply_symm_apply, hRev]
    simp [bottom]
  have hAbove : ¬ g + 1 ≤ j.val := by
    have h := j.isLt
    omega
  intro he
  have hSign := congrFun he bottom
  rcases lt_or_gt_of_ne (hDir bottom) with hNeg | hPos
  · simp [gapSigns, hLeft, hRight, hAbove, hNeg, not_lt_of_ge hNeg.le] at hSign
  · simp [gapSigns, hLeft, hRight, hAbove, hPos, not_lt_of_ge hPos.le] at hSign

private theorem reverse_sweep_step {g m : ℕ}
    (rank : Fin m → Fin (g + 1)) (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
    (hStep : ∀ t, order t.succ = (swapAt (rank t)).trans (order t.castSucc)) (t : Fin m) :
    order t.succ.rev = (swapAt (rank t.rev)).trans (order t.castSucc.rev) := by
  rw [Fin.rev_succ, Fin.rev_castSucc, hStep t.rev]
  apply Equiv.ext
  intro i
  simp [swapAt, Equiv.swap_apply_self]

private theorem reverse_crossing_labels {g m : ℕ}
    (rank : Fin m → Fin (g + 1)) (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
    (hStep : ∀ t, order t.succ = (swapAt (rank t)).trans (order t.castSucc)) (t : Fin m) :
    crossingLabels (fun u => rank u.rev) (fun k => order k.rev) t =
      crossingLabels rank order t.rev := by
  change {order t.castSucc.rev (rank t.rev).castSucc, order t.castSucc.rev (rank t.rev).succ} =
    {order t.rev.castSucc (rank t.rev).castSucc, order t.rev.castSucc (rank t.rev).succ}
  rw [Fin.rev_castSucc, hStep t.rev]
  simp only [Equiv.trans_apply, swapAt, Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact Finset.pair_comm _ _

/-- The two gap counts are disjoint from each other and from all edges
on the upper and lower envelopes of the chosen sweep. -/
theorem count_gap_and_envelope_edges {g m : ℕ}
    {a : Forms605 2 (g + 2)} {b : Fin (g + 2) → ℝ} (hSimple : simple605 a b)
    (e d : E605 2) (h v : E605 2 →ₗ[ℝ] ℝ) (hDir : ∀ j, a j d ≠ 0)
    (hdX : h d = 0) (heX : h e = 1) (hFrame : ∀ p, p = h p • e + v p • d)
    (event : Fin m ≃ CrossingIndex (g + 2)) (sample : Fin (m + 1) → ℝ)
    (rank : Fin m → Fin (g + 1)) (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
    (hStep : ∀ t, order t.succ = (swapAt (rank t)).trans (order t.castSucc))
    (hRev : ∀ i, order (Fin.last m) i = order 0 i.rev)
    (hPairs : ∀ t, crossingLabels rank order t = (event t).val)
    (hSorted : ∀ k, StrictMono (heightAt (fun i => -(a i e) / a i d) (fun i => b i / a i d)
      (sample k) ∘ order k))
    (hSamples : ∀ (k : Fin (m + 1)) (t : Fin m),
      (t.val < k.val → h (crossingPoint hSimple (event t)) < sample k) ∧
      (k.val ≤ t.val → sample k < h (crossingPoint hSimple (event t))))
    (hUnbounded : ∀ cut,
      ¬ bounded605 (region605 a b (gapSigns a d (order 0) cut)) ∧
      ¬ bounded605 (region605 a b (gapSigns a d (order (Fin.last m)) cut))) :
    2 * g + (envelopeEdges hSimple d).card ≤ (externalEdges hSimple).card := by
  classical
  have hRank := rank_surjective_of_reversal rank order hStep hRev
  obtain ⟨left, hLeftInj, hLeftOn⟩ :=
    left_gap_incidences_inject_into_external_edges hSimple e d h v
      hdX heX hFrame hDir event sample rank order hStep hRank hPairs hSorted hSamples
      (fun cut => (hUnbounded cut).1)
  let reflectedRank (t : Fin m) := rank t.rev
  let reflectedOrder (t : Fin (m + 1)) := order t.rev
  let reflectedEvent := (Fin.revPerm (n := m)).trans event
  let reflectedSample (t : Fin (m + 1)) := -sample t.rev
  have hRefRank : Function.Surjective reflectedRank := hRank.comp Fin.rev_surjective
  have hRefHeight (t : Fin (m + 1)) (i : Fin (g + 2)) :
      heightAt (fun j => -(a j (-e)) / a j d) (fun j => b j / a j d)
        (reflectedSample t) i =
      heightAt (fun j => -(a j e) / a j d) (fun j => b j / a j d) (sample t.rev) i := by
    simp [heightAt, reflectedSample, neg_div]
  have hRefSorted (t : Fin (m + 1)) : StrictMono
      (heightAt (fun i => -(a i (-e)) / a i d) (fun i => b i / a i d)
        (reflectedSample t) ∘ reflectedOrder t) := by
    intro i j hij
    change heightAt _ _ _ _ < heightAt _ _ _ _
    rw [hRefHeight, hRefHeight]
    exact hSorted t.rev hij
  have hRefSamples (k : Fin (m + 1)) (t : Fin m) :
      (t.val < k.val → (-h) (crossingPoint hSimple (reflectedEvent t)) < reflectedSample k) ∧
      (k.val ≤ t.val → reflectedSample k < (-h) (crossingPoint hSimple (reflectedEvent t))) := by
    constructor
    · intro he
      have hk : k.rev.val ≤ t.rev.val := by
        simp only [Fin.val_rev]
        have ht := t.isLt
        have hk := k.isLt
        omega
      exact neg_lt_neg ((hSamples k.rev t.rev).2 hk)
    · intro he
      have hk : t.rev.val < k.rev.val := by
        simp only [Fin.val_rev]
        have ht := t.isLt
        have hk := k.isLt
        omega
      exact neg_lt_neg ((hSamples k.rev t.rev).1 hk)
  obtain ⟨right, hRightInj, hRightOn⟩ :=
    left_gap_incidences_inject_into_external_edges hSimple (-e) d (-h) v
      (by simp [hdX]) (by simp [heX]) (fun p => by simpa using hFrame p)
      hDir reflectedEvent reflectedSample reflectedRank reflectedOrder
      (reverse_sweep_step rank order hStep) hRefRank
      (fun t => (reverse_crossing_labels rank order hStep t).trans (hPairs t.rev))
      hRefSorted hRefSamples (fun cut => by simpa [reflectedOrder] using (hUnbounded cut).2)
  have hDisjoint (x : leftIncidences rank hRank) (y : leftIncidences reflectedRank hRefRank) :
      left x ≠ right y := by
    intro he
    have hy := hRightOn y
    rw [← he] at hy
    have hEqual := externalOn_unique (by omega) hSimple (hLeftOn x) hy
    exact opposite_end_gap_signs_distinct a d hDir order hRev _ _
      (by simpa [reflectedOrder] using hEqual)
  let gaps := Sum.elim left right
  have hGaps : Function.Injective gaps := by
    rintro (x | y) (z | w) he
    · exact congrArg Sum.inl (hLeftInj he)
    · exact (hDisjoint x w he).elim
    · exact (hDisjoint z y he.symm).elim
    · exact congrArg Sum.inr (hRightInj he)
  have hEnvDisjoint (x : Sum (leftIncidences rank hRank) (leftIncidences reflectedRank hRefRank))
      (y : envelopeEdges hSimple d) : gaps x ≠ y.val := by
    intro he
    obtain ⟨above, hOn⟩ := (Finset.mem_filter.mp y.property).2
    rw [← he] at hOn
    rcases x with xl | xr
    · have hSame := externalOn_unique (by omega) hSimple hOn (hLeftOn xl)
      exact envelope_signs_ne_gap a d hDir above _ _ hSame
    · have hSame := externalOn_unique (by omega) hSimple hOn (hRightOn xr)
      exact envelope_signs_ne_gap a d hDir above _ _ hSame
  let assign : Sum _ (envelopeEdges hSimple d) → externalEdges hSimple :=
    Sum.elim gaps Subtype.val
  have hAssign : Function.Injective assign := by
    rintro (x | y) (z | w) he
    · exact congrArg Sum.inl (hGaps he)
    · exact (hEnvDisjoint x w he).elim
    · exact (hEnvDisjoint z y he.symm).elim
    · exact congrArg Sum.inr (Subtype.ext he)
  have hTotal := Fintype.card_le_of_injective assign hAssign
  simp only [Fintype.card_sum, Fintype.card_coe] at hTotal
  have hl := leftIncidences_card_ge rank hRank
  have hr := leftIncidences_card_ge reflectedRank hRefRank
  omega

/-- The two gap families alone give 2(n−2) distinct external edges. -/
theorem exterior_edges_ge_twice_lines_sub_two {g : ℕ} {a : Forms605 2 (g + 2)}
    {b : Fin (g + 2) → ℝ} (hSimple : simple605 a b) :
    2 * g ≤ (externalEdges hSimple).card := by
  obtain ⟨_, hu⟩ := exists_unbounded_region a b
  obtain ⟨d,e,h,v,_,event,sample,rank,order,_,hDir,hdX,heX,hFrame,_,hStep,hRev,_,hPairs,
    hSorted,hSamples,hUnbounded⟩ := ArrangementSweepTrace.exists_trace hSimple hu
  have hc := count_gap_and_envelope_edges hSimple e d h v hDir hdX heX hFrame event sample
    rank order hStep hRev hPairs hSorted hSamples hUnbounded
  omega

/-- At least one envelope has a finite edge, adding one to the gap
bound in every simple arrangement of at least three lines. -/
theorem exterior_edges_ge_twice_lines_sub_three {g : ℕ} {a : Forms605 2 (g + 2)}
    {b : Fin (g + 2) → ℝ} (hg : 0 < g) (hSimple : simple605 a b) :
    2 * g + 1 ≤ (externalEdges hSimple).card := by
  classical
  obtain ⟨_, hu⟩ := exists_unbounded_region a b
  obtain ⟨d,e,h,v,_,event,sample,rank,order,_,hDir,hdX,heX,hFrame,_,hStep,hRev,hOnce,hPairs,
    hSorted,hSamples,hUnbounded⟩ := ArrangementSweepTrace.exists_trace hSimple hu
  obtain ⟨above, start, close, hBefore, hStart, hClose⟩ :=
    two_crossings_share_an_envelope hg rank order hStep hRev hOnce
  obtain ⟨edge, hOn⟩ := envelope_edge_of_two_crossings hSimple e d h v hdX heX hFrame hDir
    event sample rank order hStep hPairs hSorted hSamples above start close hBefore hStart hClose
  have hMem : edge ∈ envelopeEdges hSimple d :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, above, hOn⟩
  have hc := count_gap_and_envelope_edges hSimple e d h v hDir hdX heX hFrame event sample
    rank order hStep hRev hPairs hSorted hSamples hUnbounded
  have hp := Finset.card_pos.mpr ⟨edge, hMem⟩
  omega

end SweepBothCounts
