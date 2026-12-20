import ArrangementSweepTrace
import SweepBoundaryCrossings
import SweepExposedSegment

namespace SweepGapEdge

open SweepDirections SweepAdjacentSwap SweepOrder SweepGapSigns SweepExposedSegment

private theorem other_line_of_crossing {n : ℕ} (T : CrossingIndex n) {i : Fin n}
    (hi : i ∈ T.val) : ∃ j, i ≠ j ∧ j ∈ T.val := by
  obtain ⟨u, v, hne, he⟩ := Finset.card_eq_two.mp T.property
  rw [he] at hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact ⟨v, hne, by simp [he]⟩
  · exact ⟨u, hne.symm, by simp [he]⟩

private theorem same_point_on_line {n : ℕ}
    {a : Forms605 2 n} {b : Fin n → ℝ} (i : Fin n) (e d : E605 2)
    (horizontal vertical : E605 2 →ₗ[ℝ] ℝ)
    (hFrame : ∀ p, p = horizontal p • e + vertical p • d) (hDir : a i d ≠ 0)
    {p q : E605 2} (hp : a i p = b i) (hq : a i q = b i) (hEqual : horizontal p = horizontal q) :
    p = q := by
  have hP := congrArg (a i) (hFrame p)
  have hQ := congrArg (a i) (hFrame q)
  simp only [map_add, map_smul, smul_eq_mul, hp, hq] at hP hQ
  rw [hEqual] at hP
  have hVertical : vertical p = vertical q := by
    apply mul_right_cancel₀ hDir
    linarith
  exact (hFrame p).trans (by rw [hEqual, hVertical, ← hFrame q])

/-- Consecutive crossings on a line give an external edge when a point
strictly between their projections belongs to the unbounded region. -/
theorem consecutive_events_external_edge {g m : ℕ}
    {a : Forms605 2 (g + 2)} {b : Fin (g + 2) → ℝ} (hSimple : simple605 a b)
    (e d : E605 2) (horizontal vertical : E605 2 →ₗ[ℝ] ℝ)
    (hFrame : ∀ p, p = horizontal p • e + vertical p • d)
    (event : Fin m ≃ CrossingIndex (g + 2))
    (hTime : StrictMono (horizontal ∘ crossingPoint hSimple ∘ event))
    (s : Fin (g + 2) → Bool) (hUnbounded : ¬ bounded605 (region605 a b s))
    (start endpoint : Fin m) (line : Fin (g + 2)) (hLt : start < endpoint)
    (hDir : a line d ≠ 0) (hStartLine : line ∈ (event start).val)
    (hEndLine : line ∈ (event endpoint).val)
    (hNoLine : ∀ u : Fin m, start < u → u < endpoint → line ∉ (event u).val)
    (witness : E605 2) (hGap : witness ∈ region605 a b s) (hWitnessLine : a line witness = b line)
    (hX0 : horizontal (crossingPoint hSimple (event start)) < horizontal witness)
    (hX1 : horizontal witness < horizontal (crossingPoint hSimple (event endpoint))) :
    flipSign s line ∈ cells605 a b ∧ edge605 (region605 a b s)
      (crossingPoint hSimple (event start)) (crossingPoint hSimple (event endpoint)) ∧
    edge605 (region605 a b (flipSign s line))
      (crossingPoint hSimple (event start)) (crossingPoint hSimple (event endpoint)) ∧
    lineSection a b s line = {r | ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ r =
      interpolate (crossingPoint hSimple (event start)) (crossingPoint hSimple (event endpoint)) u} := by
  let point (t : Fin m) : E605 2 := crossingPoint hSimple (event t)
  let time (t : Fin m) : ℝ := horizontal (point t)
  let x := horizontal witness
  change StrictMono time at hTime
  have hPointNe : point start ≠ point endpoint := fun he =>
    (hTime hLt).ne (congrArg horizontal he)
  have hStart := crossingPoint_on_lines hSimple (event start) line hStartLine
  have hEnd := crossingPoint_on_lines hSimple (event endpoint) line hEndLine
  change a line (point start) = b line at hStart
  change a line (point endpoint) = b line at hEnd
  obtain ⟨j, hJ, hj⟩ := other_line_of_crossing (event start) hStartLine
  obtain ⟨k, hK, hk⟩ := other_line_of_crossing (event endpoint) hEndLine
  have hjOn := crossingPoint_on_lines hSimple (event start) j hj
  have hkOn := crossingPoint_on_lines hSimple (event endpoint) k hk
  let segment := interpolate (point start) (point endpoint)
  have hOnLine (t : ℝ) : a line (segment t) = b line := by
    change a line (interpolate _ _ t) = b line
    rw [map_interpolate, hStart, hEnd]
    ring
  have hNoCross (l : Fin (g + 2)) (hDifferent : l ≠ line) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
      a l (segment t) ≠ b l := by
    intro hEqual
    let T : CrossingIndex (g + 2) :=
      ⟨{line,l}, Finset.card_eq_two.mpr ⟨line, l, hDifferent.symm, rfl⟩⟩
    have he : segment t = crossingPoint hSimple T := by
      apply eq_crossingPoint
      intro i hi
      change i ∈ ({line,l} : Finset (Fin (g + 2))) at hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hOnLine t
      · exact hEqual
    let u := event.symm T
    have hu : event u = T := event.apply_symm_apply T
    have habs : time u = (1 - t) * time start + t * time endpoint := by
      change horizontal (crossingPoint hSimple (event u)) = _
      rw [hu, ← he]
      exact map_interpolate horizontal _ _ _
    have hA : time start < time u := by
      rw [habs]
      linarith [mul_pos ht0 (sub_pos.mpr (hTime hLt))]
    have hB : time u < time endpoint := by
      rw [habs]
      linarith [mul_pos (sub_pos.mpr ht1) (sub_pos.mpr (hTime hLt))]
    have hm : line ∈ (event u).val := by rw [hu]; simp [T]
    exact hNoLine u (hTime.lt_iff_lt.mp hA) (hTime.lt_iff_lt.mp hB) hm
  let v := (x - time start) / (time endpoint - time start)
  have hDelta : 0 < time endpoint - time start := sub_pos.mpr (hTime hLt)
  have hv0 : 0 < v := div_pos (sub_pos.mpr hX0) hDelta
  have hv1 : v < 1 := (div_lt_iff₀ hDelta).mpr (by linarith)
  have hv : v * (time endpoint - time start) = x - time start := div_mul_cancel₀ _ hDelta.ne'
  have hProj : horizontal (segment v) = x := by
    change horizontal (interpolate _ _ v) = _
    rw [map_interpolate]
    change (1 - v) * time start + v * time endpoint = x
    linarith [hv]
  have hSegWitness : segment v = witness :=
    same_point_on_line line e d horizontal vertical hFrame hDir
      (hOnLine v) hWitnessLine hProj
  have hSegGap : interpolate (point start) (point endpoint) v ∈ region605 a b s := by
    change segment v ∈ region605 a b s
    rw [hSegWitness]
    exact hGap
  have hEdge := consecutive_crossings_give_external_edge (by omega) hSimple hUnbounded hJ hK
    hPointNe hStart hEnd hjOn hkOn hNoCross hv0 hv1 hSegGap
  exact ⟨hEdge.2.2.2.1, hEdge.2.2.1, hEdge.2.2.2.2.2.2⟩

/-- A neighboring crossing before the first closing event gives a
finite edge on the original left gap, and a bounded cell on its other
side. The endpoints are actual crossings of the frozen arrangement. -/
theorem left_boundary_crossing_gives_external_edge {g m : ℕ}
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
    (cut : Fin (g + 1)) (start close : Fin m)
    (hBefore : start < close)
    (hNoClose : ∀ t : Fin m, t < close → rank t ≠ cut)
    (hNeighbor : (rank start).val + 1 = cut.val ∨ cut.val + 1 = (rank start).val)
    (hClose : rank close = cut)
    (hUnbounded : ¬ bounded605 (region605 a b (gapSigns a d (order 0) cut))) :
    ∃ (endpoint : Fin m) (line : Fin (g + 2)),
      start < endpoint ∧ endpoint ≤ close ∧ line ∈ (event start).val ∧ line ∈ (event endpoint).val ∧
      ((rank start).val + 1 = cut.val ∧ line = order start.succ (rank start).succ ∨
        cut.val + 1 = (rank start).val ∧ line = order start.succ (rank start).castSucc) ∧
      (∀ t : Fin m, start < t → t < endpoint → line ∉ (event t).val) ∧
      (let s := gapSigns a d (order 0) cut
       flipSign s line ∈ cells605 a b ∧ edge605 (region605 a b s)
         (crossingPoint hSimple (event start)) (crossingPoint hSimple (event endpoint)) ∧
       edge605 (region605 a b (flipSign s line))
         (crossingPoint hSimple (event start)) (crossingPoint hSimple (event endpoint)) ∧
       lineSection a b s line = {r | ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ r =
         interpolate (crossingPoint hSimple (event start)) (crossingPoint hSimple (event endpoint)) u}) := by
  obtain ⟨endpoint, pos, line, hLt, hLe, hSide, hWhich, hStartLine, hEndLine, hStay, hNoLine⟩ :=
    SweepBoundaryCrossings.left_boundary_has_next_crossing rank order hStep cut start close
      hBefore hNeighbor hClose
  rw [hPairs] at hStartLine hEndLine
  let s := gapSigns a d (order 0) cut
  let point (t : Fin m) : E605 2 := crossingPoint hSimple (event t)
  let time (t : Fin m) : ℝ := horizontal (point t)
  have hTime : StrictMono time := by
    intro t u htu
    exact ((hSamples t.succ t).1 (Nat.lt_succ_self _)).trans
      ((hSamples t.succ u).2 htu)
  let x := sample start.succ
  let height := heightAt (fun i => -(a i e) / a i d) (fun i => b i / a i d) x
  let y := height line
  let witness := x • e + y • d
  have hY : order start.succ pos = line := hStay start.succ (Nat.lt_succ_self _) hLt
  have hOrd := hSorted start.succ
  have hAdjacent : cut.castSucc ≤ cut.succ := (Nat.lt_succ_self cut.val).le
  have hGap : witness ∈ region605 a b s := by
    apply gap_interval_in_entry_region e d hDir rank order hStep cut start.succ
      (fun u hu => hNoClose u ((Nat.lt_succ_iff.mp hu).trans_lt hBefore)) x y hOrd
    · have hPos : cut.castSucc ≤ pos := by
        rcases hSide with rfl | rfl
        · exact le_rfl
        · exact hAdjacent
      change height (order start.succ cut.castSucc) ≤ height line
      rw [← hY]
      exact hOrd.monotone hPos
    · have hPos : pos ≤ cut.succ := by
        rcases hSide with rfl | rfl
        · exact hAdjacent
        · exact le_rfl
      change height line ≤ height (order start.succ cut.succ)
      rw [← hY]
      exact hOrd.monotone hPos
  have hWitnessLine : a line witness = b line := by
    have he := residual_eq a b e d hDir line x y
    change a line witness - b line = a line d * (y - y) at he
    exact sub_eq_zero.mp (by simpa only [sub_self, mul_zero] using he)
  have hX : horizontal witness = x := by simp [witness, smul_eq_mul, hdX, heX]
  have hX0 : time start < x := (hSamples start.succ start).1 (Nat.lt_succ_self _)
  have hX1 : x < time endpoint := (hSamples start.succ endpoint).2 hLt
  have hNoLineAt (t : Fin m) (ht0 : start < t) (ht1 : t < endpoint) : line ∉ (event t).val := by
    simpa only [hPairs] using hNoLine t ht0 ht1
  have hEdge := consecutive_events_external_edge hSimple e d horizontal vertical hFrame event
    hTime s hUnbounded start endpoint line hLt (hDir line) hStartLine hEndLine hNoLineAt
    witness hGap hWitnessLine (hX0.trans_le hX.symm.le) (hX.le.trans_lt hX1)
  exact ⟨endpoint, line, hLt, hLe, hStartLine, hEndLine, hWhich, hNoLineAt, hEdge⟩

/-- Two left gap incidences at the same crossing cannot choose the same
line unless they refer to the same gap. -/
theorem gap_unique_from_crossing_and_line {g m : ℕ}
    (rank : Fin m → Fin (g + 1)) (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
    (start : Fin m) (line : Fin (g + 2)) (i j : Fin (g + 1))
    (hi : ((rank start).val + 1 = i.val ∧ line = order start.succ (rank start).succ) ∨
      (i.val + 1 = (rank start).val ∧ line = order start.succ (rank start).castSucc))
    (hj : ((rank start).val + 1 = j.val ∧ line = order start.succ (rank start).succ) ∨
      (j.val + 1 = (rank start).val ∧ line = order start.succ (rank start).castSucc)) :
    i = j := by
  rcases hi with ⟨hi, hiLine⟩ | ⟨hi, hiLine⟩ <;>
    rcases hj with ⟨hj, hjLine⟩ | ⟨hj, hjLine⟩
  · exact Fin.ext (hi.symm.trans hj)
  · have hPos := (order start.succ).injective (hiLine.symm.trans hjLine)
    have hVal := congrArg Fin.val hPos
    simp at hVal
  · have hPos := (order start.succ).injective (hjLine.symm.trans hiLine)
    have hVal := congrArg Fin.val hPos
    simp at hVal
  · apply Fin.ext
    omega

end SweepGapEdge
