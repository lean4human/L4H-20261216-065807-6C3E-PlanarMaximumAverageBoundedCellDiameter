import SweepGapEdge

namespace SweepLeftCount

open SweepDirections SweepAdjacentSwap SweepOrder SweepGapSigns SweepIncidenceCount SweepExposedSegment

/-- An external edge is indexed by its supporting line and the unordered
pair of endpoints. The two adjacent sign regions and the bounded cell
are certified by the frozen predicates. -/
def externalOn {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (s : Fin n → Bool) (edge : Fin n × Finset (CrossingIndex n)) : Prop :=
  ¬ bounded605 (region605 a b s) ∧ ∃ T U : CrossingIndex n,
    T ≠ U ∧ edge.2 = {T,U} ∧ edge.1 ∈ T.val ∧ edge.1 ∈ U.val ∧
    flipSign s edge.1 ∈ cells605 a b ∧
    edge605 (region605 a b s) (crossingPoint hSimple T) (crossingPoint hSimple U) ∧
    edge605 (region605 a b (flipSign s edge.1)) (crossingPoint hSimple T)
      (crossingPoint hSimple U) ∧
    lineSection a b s edge.1 = {r | ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ r =
      interpolate (crossingPoint hSimple T) (crossingPoint hSimple U) u}

noncomputable def externalEdges {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) : Finset (Fin n × Finset (CrossingIndex n)) := by
  classical
  exact Finset.univ.filter fun edge => ∃ s, externalOn hSimple s edge

theorem externalOn_unique {n : ℕ} (hn : 2 ≤ n) {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {s t : Fin n → Bool} {edge : Fin n × Finset (CrossingIndex n)}
    (hs : externalOn hSimple s edge) (ht : externalOn hSimple t edge) : s = t := by
  classical
  obtain ⟨hS, P, Q, _, hEnds, _, _, _, hEdge, _, hSec⟩ := hs
  obtain ⟨hT, R, S, _, hEnds', _, _, _, _, _, hSec'⟩ := ht
  let p := crossingPoint hSimple P
  let q := crossingPoint hSimple Q
  have pointAt {s : Fin n → Bool} {x y : E605 2} (h : lineSection a b s edge.1 =
      {r | ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ r = interpolate x y u}) :
      x ∈ lineSection a b s edge.1 ∧ y ∈ lineSection a b s edge.1 := by
    rw [h]
    exact ⟨⟨0, le_rfl, by norm_num, by simp [interpolate]⟩,
      ⟨1, by norm_num, le_rfl, by simp [interpolate]⟩⟩
  obtain ⟨hp, hq⟩ := pointAt hSec
  obtain ⟨hr, hs'⟩ := pointAt hSec'
  have hPair : ({P,Q} : Finset (CrossingIndex n)) = {R,S} := hEnds.symm.trans hEnds'
  have hMember (X : CrossingIndex n) (hX : X ∈ ({P,Q} : Finset (CrossingIndex n))) :
      crossingPoint hSimple X ∈ region605 a b t := by
    rw [hPair] at hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl
    · exact hr.1
    · exact hs'.1
  exact unbounded_side_unique hn hSimple hEdge.1 hp hq
    (hMember P (by simp)) (hMember Q (by simp)) hS hT (bounded_lineSection_of_segment hSec)

private theorem smaller_endpoint_unique {m : ℕ} {u v w z : Fin m}
    (hu : u < v) (hw : w < z) (he : ({u,v} : Finset (Fin m)) = {w,z}) : u = w := by
  have hup : u = w ∨ u = z := by
    have h : u ∈ ({u,v} : Finset (Fin m)) := by simp
    simpa [he] using h
  have hwp : w = u ∨ w = v := by
    have h : w ∈ ({w,z} : Finset (Fin m)) := by simp
    simpa [← he] using h
  rcases hup with h | h
  · exact h
  · rcases hwp with h' | h'
    · exact h'.symm
    · have h₁ : z < w := h ▸ h' ▸ hu
      exact (lt_asymm hw h₁).elim

/-- The left gap incidences inject into the actual external edges.
Consequently at least g distinct external edges are justified by the
left gap cells alone in an arrangement of g+2 lines. -/
theorem left_gap_incidences_inject_into_external_edges {g m : ℕ}
    {a : Forms605 2 (g + 2)} {b : Fin (g + 2) → ℝ} (hSimple : simple605 a b)
    (e d : E605 2) (horizontal vertical : E605 2 →ₗ[ℝ] ℝ)
    (hdX : horizontal d = 0) (heX : horizontal e = 1)
    (hFrame : ∀ p, p = horizontal p • e + vertical p • d)
    (hDir : ∀ j, a j d ≠ 0)
    (event : Fin m ≃ CrossingIndex (g + 2)) (sample : Fin (m + 1) → ℝ)
    (rank : Fin m → Fin (g + 1)) (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
    (hStep : ∀ t, order t.succ = (swapAt (rank t)).trans (order t.castSucc))
    (hRank : Function.Surjective rank)
    (hPairs : ∀ t, crossingLabels rank order t = (event t).val)
    (hSorted : ∀ k, StrictMono (heightAt (fun i => -(a i e) / a i d) (fun i => b i / a i d)
      (sample k) ∘ order k))
    (hSamples : ∀ (k : Fin (m + 1)) (t : Fin m),
      (t.val < k.val → horizontal (crossingPoint hSimple (event t)) < sample k) ∧
      (k.val ≤ t.val → sample k < horizontal (crossingPoint hSimple (event t))))
    (hUnbounded : ∀ cut, ¬ bounded605 (region605 a b (gapSigns a d (order 0) cut))) :
    ∃ assign : (leftIncidences rank hRank) → externalEdges hSimple,
      Function.Injective assign ∧
      ∀ x, externalOn hSimple (gapSigns a d (order 0) x.val.1) (assign x).val := by
  classical
  have hCert (x : leftIncidences rank hRank) :
      ∃ (stop : Fin m) (line : Fin (g + 2)), x.val.2 < stop ∧
        (((rank x.val.2).val + 1 = x.val.1.val ∧ line = order x.val.2.succ (rank x.val.2).succ) ∨
          (x.val.1.val + 1 = (rank x.val.2).val ∧ line = order x.val.2.succ (rank x.val.2).castSucc)) ∧
        externalOn hSimple (gapSigns a d (order 0) x.val.1)
          (line, {event x.val.2, event stop}) := by
    let cut := x.val.1
    let start := x.val.2
    let close := (eventsAt rank cut).min' (eventsAt_nonempty hRank cut)
    have hClose : rank close = cut :=
      (Finset.mem_filter.mp (Finset.min'_mem _ (eventsAt_nonempty hRank cut))).2
    have hFirst (t : Fin m) (ht : t < close) : rank t ≠ cut := by
      intro he
      have hMem : t ∈ eventsAt rank cut :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
      exact (not_le_of_gt ht) (Finset.min'_le _ _ hMem)
    have hInfo := (Finset.mem_filter.mp
      (show x.val ∈ incidences rank
        (fun i => (eventsAt rank i).min' (eventsAt_nonempty hRank i)) (· < ·) from x.property)).2
    obtain ⟨stop, line, hLt, _, hStart, hStop, hKey, _, hCell, hEdge, hNeighbor, hSection⟩ :=
      SweepGapEdge.left_boundary_crossing_gives_external_edge hSimple e d horizontal vertical
        hdX heX hFrame hDir event sample rank order hStep hPairs hSorted hSamples cut start close
        hInfo.2 hFirst hInfo.1 hClose (hUnbounded cut)
    exact ⟨stop, line, hLt, hKey, hUnbounded cut,
      event start, event stop, fun he => hLt.ne (event.injective he), rfl,
      hStart, hStop, hCell, hEdge, hNeighbor, hSection⟩
  choose stop line hOrder hKey hEdge using hCert
  let assign (x : leftIncidences rank hRank) : externalEdges hSimple :=
    ⟨(line x, {event x.val.2, event (stop x)}),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hEdge x⟩⟩
  refine ⟨assign, fun x y he => ?_, hEdge⟩
  have hData := congrArg Subtype.val he
  have hEqualLine : line x = line y := congrArg Prod.fst hData
  have hEqualEnds := congrArg Prod.snd hData
  change ({event x.val.2, event (stop x)} : Finset (CrossingIndex (g + 2))) =
    {event y.val.2, event (stop y)} at hEqualEnds
  have hIndices :
      ({x.val.2, stop x} : Finset (Fin m)) = {y.val.2, stop y} := by
    simpa only [Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply,
      Equiv.symm_apply_apply] using congrArg (Finset.map event.symm.toEmbedding) hEqualEnds
  have hStart := smaller_endpoint_unique (hOrder x) (hOrder y) hIndices
  have hY := hKey y
  rw [← hStart, ← hEqualLine] at hY
  have hCut := SweepGapEdge.gap_unique_from_crossing_and_line rank order x.val.2 (line x)
    x.val.1 y.val.1 (hKey x) hY
  exact Subtype.ext (Prod.ext hCut hStart)

theorem exterior_edges_ge_left_gaps {g m : ℕ} {a : Forms605 2 (g + 2)}
    {b : Fin (g + 2) → ℝ} (hSimple : simple605 a b)
    (rank : Fin m → Fin (g + 1)) (hRank : Function.Surjective rank)
    (hInject : ∃ assign : (leftIncidences rank hRank) → externalEdges hSimple,
      Function.Injective assign) : g ≤ (externalEdges hSimple).card := by
  obtain ⟨assign, hAssign⟩ := hInject
  exact (leftIncidences_card_ge rank hRank).trans (Finset.card_le_card_of_injective hAssign)

theorem exists_unbounded_region {n : ℕ} (a : Forms605 2 n) (b : Fin n → ℝ) :
    ∃ s : Fin n → Bool, ¬ bounded605 (region605 a b s) := by
  classical
  by_contra! h
  choose r hr using h
  let bound := ∑ s, |r s|
  let p : E605 2 := fun _ => bound + 1
  let s (i : Fin n) : Bool := decide (a i p ≤ b i)
  have hp : p ∈ region605 a b s := by
    intro i
    by_cases he : a i p ≤ b i
    · simp [s, he]
    · simp [s, he, (lt_of_not_ge he).le]
  have hBound : r s ≤ bound :=
    (le_abs_self (r s)).trans
      (Finset.single_le_sum (f := fun t => |r t|) (fun _ _ => abs_nonneg _) (Finset.mem_univ s))
  have hCoordinate := (le_abs_self (p 0)).trans (hr s p hp 0)
  change bound + 1 ≤ r s at hCoordinate
  linarith

/-- The left-gap part of the sweep gives at least n−2 actual external
edges of every frozen simple planar arrangement of n lines. -/
theorem exterior_edges_ge_lines_sub_two {g : ℕ} {a : Forms605 2 (g + 2)}
    {b : Fin (g + 2) → ℝ} (hSimple : simple605 a b) : g ≤ (externalEdges hSimple).card := by
  obtain ⟨_, hu⟩ := exists_unbounded_region a b
  obtain ⟨d,e,h,v,_,event,sample,rank,order,_,hDir,hdX,heX,hFrame,_,hStep,hRev,_,hPairs,
    hSorted,hSamples,hUnbounded⟩ := ArrangementSweepTrace.exists_trace hSimple hu
  have hRank := rank_surjective_of_reversal rank order hStep hRev
  apply exterior_edges_ge_left_gaps hSimple rank hRank
  obtain ⟨assign, hInject, _⟩ := left_gap_incidences_inject_into_external_edges hSimple e d h v
    hdX heX hFrame hDir event sample rank order hStep hRank hPairs hSorted hSamples
      (fun cut => (hUnbounded cut).1)
  exact ⟨assign, hInject⟩

end SweepLeftCount
