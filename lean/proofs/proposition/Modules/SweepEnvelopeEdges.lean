import SweepLeftCount

namespace SweepEnvelopeEdges

open SweepDirections SweepAdjacentSwap SweepOrder SweepGapSigns SweepIncidenceCount
open SweepBoundaryCrossings SweepGapEdge SweepLeftCount

noncomputable def envelopeSigns {g : ℕ} (a : Forms605 2 (g + 2)) (d : E605 2)
    (above : Bool) (i : Fin (g + 2)) : Bool :=
  if above then decide (a i d < 0) else decide (0 < a i d)

noncomputable def envelopeEdges {g : ℕ} {a : Forms605 2 (g + 2)}
    {b : Fin (g + 2) → ℝ} (hSimple : simple605 a b) (d : E605 2) :
    Finset (externalEdges hSimple) := by
  classical
  exact Finset.univ.filter fun edge => ∃ above, externalOn hSimple (envelopeSigns a d above) edge.val

def envelopePosition (g : ℕ) (above : Bool) : Fin (g + 2) :=
  if above then Fin.last (g + 1) else 0

def envelopeRank (g : ℕ) (above : Bool) : Fin (g + 1) :=
  if above then Fin.last g else 0

theorem envelopeSigns_eq_or_flip {g : ℕ} {a : Forms605 2 (g + 2)} {d : E605 2}
    {s : Fin (g + 2) → Bool} (hs : ∀ i, 0 < signedNormal a s i d) :
    envelopeSigns a d true = s ∧ envelopeSigns a d false = fun i => !(s i) := by
  constructor <;> funext i
  all_goals
    have hi := hs i
    cases he : s i
    · have hPos : 0 < a i d := by simpa [signedNormal, he] using hi
      simp [envelopeSigns, hPos, not_lt_of_ge hPos.le]
    · have hNeg : a i d < 0 := by simpa [signedNormal, he] using hi
      simp [envelopeSigns, hNeg, not_lt_of_ge hNeg.le]

theorem envelope_region_unbounded {g : ℕ}
    (a : Forms605 2 (g + 2)) (b : Fin (g + 2) → ℝ) (d : E605 2)
    (hDir : ∀ j, a j d ≠ 0) (above : Bool) :
    ¬ bounded605 (region605 a b (envelopeSigns a d above)) := by
  let ray := if above then d else -d
  have hr : ∀ i, 0 < signedNormal a (envelopeSigns a d above) i ray := by
    intro j
    rcases lt_or_gt_of_ne (hDir j) with hNeg | hPos
    · cases above <;> simp [envelopeSigns, signedNormal, ray, hNeg, not_lt_of_ge hNeg.le]
    · cases above <;> simp [envelopeSigns, signedNormal, ray, hPos, not_lt_of_ge hPos.le]
  exact (strict_direction_realizes_unbounded (by omega) hr).2

theorem envelope_signs_ne_gap {g : ℕ} (a : Forms605 2 (g + 2)) (d : E605 2)
    (hDir : ∀ j, a j d ≠ 0) (above : Bool) (order : Equiv.Perm (Fin (g + 2)))
    (cut : Fin (g + 1)) : envelopeSigns a d above ≠ gapSigns a d order cut := by
  intro he
  cases above
  · let i := order cut.castSucc
    have hi : (order.symm i).val ≤ cut.val := by simp [i]
    have hEq := congrFun he i
    rcases lt_or_gt_of_ne (hDir i) with hNeg | hPos
    · simp [envelopeSigns, gapSigns, hi, hNeg, not_lt_of_ge hNeg.le] at hEq
    · simp [envelopeSigns, gapSigns, hi, hPos, not_lt_of_ge hPos.le] at hEq
  · let i := order cut.succ
    have hi : ¬ (order.symm i).val ≤ cut.val := by simp [i]
    have hEq := congrFun he i
    rcases lt_or_gt_of_ne (hDir i) with hNeg | hPos
    · simp [envelopeSigns, gapSigns, hi, hNeg, not_lt_of_ge hNeg.le] at hEq
    · simp [envelopeSigns, gapSigns, hi, hPos, not_lt_of_ge hPos.le] at hEq

private theorem point_on_envelope {g : ℕ}
    {a : Forms605 2 (g + 2)} {b : Fin (g + 2) → ℝ} (e d : E605 2)
    (hDir : ∀ j, a j d ≠ 0) (above : Bool) (x : ℝ) (order : Equiv.Perm (Fin (g + 2)))
    (hOrder : StrictMono (heightAt (fun i => -(a i e) / a i d) (fun i => b i / a i d) x ∘ order)) :
    x • e + heightAt (fun i => -(a i e) / a i d) (fun i => b i / a i d) x
        (order (envelopePosition g above)) • d ∈ region605 a b (envelopeSigns a d above) := by
  let height := heightAt (fun i => -(a i e) / a i d) (fun i => b i / a i d) x
  let y := height (order (envelopePosition g above))
  intro j
  have he := residual_eq a b e d hDir j x y
  change a j (x • e + y • d) - b j = a j d * (y - height j) at he
  change if envelopeSigns a d above j then a j (x • e + y • d) ≤ b j
    else b j ≤ a j (x • e + y • d)
  cases above
  · have hHeight : y ≤ height j := by
      have hp : (0 : Fin (g + 2)) ≤ order.symm j := Fin.zero_le _
      simpa [y, envelopePosition, Function.comp_apply] using hOrder.monotone hp
    rcases lt_or_gt_of_ne (hDir j) with hNeg | hPos
    · simp only [envelopeSigns, Bool.false_eq_true, ite_false, not_lt_of_ge hNeg.le, decide_false]
      linarith [mul_nonneg_of_nonpos_of_nonpos hNeg.le (sub_nonpos.mpr hHeight)]
    · simp only [envelopeSigns, Bool.false_eq_true, ite_false, hPos, decide_true, ite_true]
      linarith [mul_nonpos_of_nonneg_of_nonpos hPos.le (sub_nonpos.mpr hHeight)]
  · have hHeight : height j ≤ y := by
      have hp : order.symm j ≤ Fin.last (g + 1) := Fin.le_last _
      simpa [y, envelopePosition, Function.comp_apply] using hOrder.monotone hp
    rcases lt_or_gt_of_ne (hDir j) with hNeg | hPos
    · simp only [envelopeSigns, ite_true, hNeg, decide_true]
      linarith [mul_nonpos_of_nonpos_of_nonneg hNeg.le (sub_nonneg.mpr hHeight)]
    · simp only [envelopeSigns, ite_true, not_lt_of_ge hPos.le, decide_false, Bool.false_eq_true,
        ite_false]
      linarith [mul_nonneg hPos.le (sub_nonneg.mpr hHeight)]

/-- Two events on one envelope produce a finite external edge on it. -/
theorem envelope_edge_of_two_crossings {g m : ℕ}
    {a : Forms605 2 (g + 2)} {b : Fin (g + 2) → ℝ} (hSimple : simple605 a b)
    (e d : E605 2) (horizontal vertical : E605 2 →ₗ[ℝ] ℝ)
    (hdX : horizontal d = 0) (heX : horizontal e = 1)
    (hFrame : ∀ p, p = horizontal p • e + vertical p • d)
    (hDir : ∀ j, a j d ≠ 0)
    (event : Fin m ≃ CrossingIndex (g + 2)) (sample : Fin (m + 1) → ℝ)
    (rank : Fin m → Fin (g + 1)) (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
    (hStep : ∀ t, order t.succ = (swapAt (rank t)).trans (order t.castSucc))
    (hPairs : ∀ t, crossingLabels rank order t = (event t).val)
    (hSorted : ∀ k, StrictMono (heightAt (fun i => -(a i e) / a i d) (fun i => b i / a i d)
      (sample k) ∘ order k))
    (hSamples : ∀ (k : Fin (m + 1)) (t : Fin m),
      (t.val < k.val → horizontal (crossingPoint hSimple (event t)) < sample k) ∧
      (k.val ≤ t.val → sample k < horizontal (crossingPoint hSimple (event t))))
    (above : Bool) (start close : Fin m) (hBefore : start < close)
    (hStart : rank start = envelopeRank g above) (hClose : rank close = envelopeRank g above) :
    ∃ edge : externalEdges hSimple, externalOn hSimple (envelopeSigns a d above) edge.val := by
  classical
  let pos := envelopePosition g above
  have hTouch : touches pos (envelopeRank g above) := by
    cases above
    · exact Or.inl rfl
    · exact Or.inr (Fin.succ_last _).symm
  obtain ⟨endpoint, hLt, _, hStartLine, hEndLine, _, hNoLine⟩ :=
    next_crossing_at_position rank order hStep pos start close hBefore
      (hStart.symm ▸ hTouch) (hClose.symm ▸ hTouch)
  rw [hPairs] at hStartLine hEndLine
  let line := order start.succ pos
  have hNoLineAt (t : Fin m) (ht0 : start < t) (ht1 : t < endpoint) : line ∉ (event t).val := by
    simpa only [hPairs] using hNoLine t ht0 ht1
  let x := sample start.succ
  let y := heightAt (fun i => -(a i e) / a i d) (fun i => b i / a i d) x line
  let witness := x • e + y • d
  have hWitness := point_on_envelope e d hDir above x (order start.succ) (hSorted start.succ)
  have hWitnessLine : a line witness = b line := by
    have he := residual_eq a b e d hDir line x y
    change a line witness - b line = a line d * (y - y) at he
    exact sub_eq_zero.mp (by simpa only [sub_self, mul_zero] using he)
  have hX : horizontal witness = x := by simp [witness, smul_eq_mul, hdX, heX]
  have hX0 : horizontal (crossingPoint hSimple (event start)) < x :=
    (hSamples start.succ start).1 (Nat.lt_succ_self _)
  have hX1 : x < horizontal (crossingPoint hSimple (event endpoint)) :=
    (hSamples start.succ endpoint).2 hLt
  have hTime : StrictMono (horizontal ∘ crossingPoint hSimple ∘ event) := by
    intro t u htu
    exact ((hSamples t.succ t).1 (Nat.lt_succ_self _)).trans ((hSamples t.succ u).2 htu)
  have hUnbounded := envelope_region_unbounded a b d hDir above
  obtain ⟨hCell, hEdge, hNeighbor, hSection⟩ := consecutive_events_external_edge
    hSimple e d horizontal vertical hFrame event hTime (envelopeSigns a d above) hUnbounded
    start endpoint line hLt (hDir line) hStartLine hEndLine hNoLineAt witness hWitness
    hWitnessLine (hX0.trans_le hX.symm.le) (hX.le.trans_lt hX1)
  let edge : Fin (g + 2) × Finset (CrossingIndex (g + 2)) := (line, {event start,event endpoint})
  have hOn : externalOn hSimple (envelopeSigns a d above) edge :=
    ⟨hUnbounded, event start, event endpoint, fun h => hLt.ne (event.injective h), rfl,
      hStartLine, hEndLine, hCell, hEdge, hNeighbor, hSection⟩
  exact ⟨⟨edge, Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hOn⟩⟩, hOn⟩

private theorem ordered_events_of_card_ge_two {g m : ℕ} (rank : Fin m → Fin (g + 1))
    (r : Fin (g + 1)) (h : 2 ≤ (eventsAt rank r).card) :
    ∃ (start close : Fin m), start < close ∧ rank start = r ∧ rank close = r := by
  obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (eventsAt rank r).card)
  have huu := (Finset.mem_filter.mp hu).2
  have hvv := (Finset.mem_filter.mp hv).2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨u, v, hlt, huu, hvv⟩
  · exact ⟨v, u, hgt, hvv, huu⟩

theorem two_crossings_share_an_envelope {g m : ℕ} (hg : 0 < g)
    (rank : Fin m → Fin (g + 1)) (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
    (hStep : ∀ t, order t.succ = (swapAt (rank t)).trans (order t.castSucc))
    (hRev : ∀ i, order (Fin.last m) i = order 0 i.rev)
    (hOnce : Function.Injective (crossingLabels rank order)) :
    ∃ (above : Bool) (start close : Fin m), start < close ∧
      rank start = envelopeRank g above ∧ rank close = envelopeRank g above := by
  have h := envelope_changes_ge_three hg rank order hStep hRev hOnce
  by_cases hb : 2 ≤ (eventsAt rank 0).card
  · exact ⟨false, ordered_events_of_card_ge_two rank 0 hb⟩
  · have ht : 2 ≤ (eventsAt rank (Fin.last g)).card := by omega
    exact ⟨true, ordered_events_of_card_ge_two rank (Fin.last g) ht⟩

end SweepEnvelopeEdges
