import FiniteArrangementEdges

namespace FiniteEdgeIncidence

open SweepDirections SweepExposedSegment SweepLeftCount FiniteArrangementEdges

/-- A region is incident to a finite edge when its closure contains both endpoints. -/
def incident {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    (s : Fin n → Bool) (edge : Fin n × Finset (CrossingIndex n)) : Prop :=
  ∀ V ∈ edge.2, crossingPoint hSimple V ∈ region605 a b s

noncomputable def incidentEdges {n : ℕ}
    {a : Forms605 2 n} {b : Fin n → ℝ} (hSimple : simple605 a b) (s : Fin n → Bool) :
    Finset (Fin n × Finset (CrossingIndex n)) := by
  classical
  exact (finiteEdges hSimple).filter (incident hSimple s)

noncomputable def boundedSides {n : ℕ}
    {a : Forms605 2 n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    (edge : Fin n × Finset (CrossingIndex n)) : Finset (Fin n → Bool) := by
  classical
  exact (cells605 a b).filter (fun s => incident hSimple s edge)

private theorem incident_iff_endpoints {n : ℕ}
    {a : Forms605 2 n} {b : Fin n → ℝ} {hSimple : simple605 a b}
    {s : Fin n → Bool} {edge : Fin n × Finset (CrossingIndex n)}
    {T U : CrossingIndex n} (hEnds : edge.2 = {T,U}) :
    incident hSimple s edge ↔ crossingPoint hSimple T ∈ region605 a b s ∧
      crossingPoint hSimple U ∈ region605 a b s := by
  classical
  simp [incident,hEnds]

private theorem externalOn_incident {n : ℕ}
    {a : Forms605 2 n} {b : Fin n → ℝ} {hSimple : simple605 a b}
    {s : Fin n → Bool} {edge : Fin n × Finset (CrossingIndex n)}
    (hExt : externalOn hSimple s edge) : incident hSimple s edge := by
  obtain ⟨_,T,U,_,hEnds,_,_,_,_,_,hSection⟩ := hExt
  have hT : crossingPoint hSimple T ∈ lineSection a b s edge.1 := by
    rw [hSection]
    exact ⟨0,le_rfl,by norm_num,by simp [interpolate]⟩
  have hU : crossingPoint hSimple U ∈ lineSection a b s edge.1 := by
    rw [hSection]
    exact ⟨1,by norm_num,le_rfl,by simp [interpolate]⟩
  exact (incident_iff_endpoints hEnds).mpr ⟨hT.1,hU.1⟩

/-- An external edge has one bounded incidence and every other finite
edge has two. -/
theorem card_boundedSides_add_external {n : ℕ} (hn : 2 ≤ n)
    {a : Forms605 2 n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    {edge : Fin n × Finset (CrossingIndex n)} (hFinite : edge ∈ finiteEdges hSimple) :
    (boundedSides hSimple edge).card + (if edge ∈ externalEdges hSimple then 1 else 0) = 2 := by
  classical
  obtain ⟨T,U,s,hNe,hEnds,hT,hU,hs,hAdj,hStrict,hBound⟩ :=
    finite_edge_has_exactly_two_sides hn hSimple hFinite
  let t := flipSign s edge.1
  have hIncident (u : Fin n → Bool) : incident hSimple u edge ↔ u = s ∨ u = t :=
    (incident_iff_endpoints hEnds).trans (hAdj u)
  have hCells (u : Fin n → Bool) (h : u = s ∨ u = t) :
      u ∈ cells605 a b ↔ bounded605 (region605 a b u) := by
    have hWitness := (hStrict u h).1
    simp [cells605,hWitness]
  have hFlip : flipSign t edge.1 = s := by
    funext l
    by_cases h : l = edge.1
    · subst l
      simp [t,flipSign]
    · simp [t,flipSign,Function.update_of_ne h]
  have hExternal (u : Fin n → Bool) (hu : u = s ∨ u = t)
      (hUnbounded : ¬ bounded605 (region605 a b u))
      (hNeighbor : flipSign u edge.1 ∈ cells605 a b)
      (hFlip' : flipSign u edge.1 = s ∨ flipSign u edge.1 = t) :
      edge ∈ externalEdges hSimple := by
    have hSide := hStrict u hu
    have hReverseSide := hStrict _ hFlip'
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,u,hUnbounded,T,U,hNe,hEnds,hT,hU,hNeighbor,
      hSide.2.1,hReverseSide.2.1,hSide.2.2⟩
  have hMem (u : Fin n → Bool) : u ∈ boundedSides hSimple edge ↔
      u ∈ cells605 a b ∧ (u = s ∨ u = t) := by
    simp [boundedSides, hIncident]
  by_cases hS : s ∈ cells605 a b
  · by_cases hT : t ∈ cells605 a b
    · have hSet : boundedSides hSimple edge = {s,t} := by
        ext u
        rw [hMem]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨And.right, fun h => ⟨h.elim (· ▸ hS) (· ▸ hT),h⟩⟩
      have hnExt : edge ∉ externalEdges hSimple := by
        intro h
        obtain ⟨u,hExt⟩ := (Finset.mem_filter.mp h).2
        have hWhere := (hIncident u).mp (externalOn_incident hExt)
        exact hExt.1 ((hCells u hWhere).mp (hWhere.elim (· ▸ hS) (· ▸ hT)))
      rw [hSet, ite_eq_right hnExt, Nat.add_zero]
      exact Finset.card_pair (show s ≠ t from hs)
    · have hSet : boundedSides hSimple edge = {s} := by
        ext u
        rw [hMem,Finset.mem_singleton]
        constructor
        · rintro ⟨hu,he | he⟩
          · exact he
          · exact (hT (he ▸ hu)).elim
        · rintro rfl
          exact ⟨hS,Or.inl rfl⟩
      have hExt : edge ∈ externalEdges hSimple :=
        hExternal t (Or.inr rfl) (fun h => hT ((hCells t (Or.inr rfl)).mpr h))
          (hFlip.symm ▸ hS) (Or.inl hFlip)
      simp [hSet,hExt]
  · have hT : t ∈ cells605 a b := hBound.resolve_left hS
    have hSet : boundedSides hSimple edge = {t} := by
      ext u
      rw [hMem,Finset.mem_singleton]
      constructor
      · rintro ⟨hu,he | he⟩
        · exact (hS (he ▸ hu)).elim
        · exact he
      · rintro rfl
        exact ⟨hT,Or.inr rfl⟩
    have hExt : edge ∈ externalEdges hSimple :=
      hExternal s (Or.inl rfl) (fun h => hS ((hCells s (Or.inl rfl)).mpr h))
        hT (Or.inr rfl)
    simp [hSet,hExt]

/-- Counting the incident finite edges over all bounded cells gives twice
the total finite-edge count less the external-edge count. -/
theorem sum_incidentEdges_add_external {g : ℕ}
    {a : Forms605 2 (g + 2)} {b : Fin (g + 2) → ℝ} (hSimple : simple605 a b) :
    (∑ s ∈ cells605 a b, (incidentEdges hSimple s).card) +
      (externalEdges hSimple).card = 2 * ((g + 2) * g) := by
  classical
  have hSwap :
      (∑ s ∈ cells605 a b, (incidentEdges hSimple s).card) =
        ∑ edge ∈ finiteEdges hSimple, (boundedSides hSimple edge).card := by
    simp only [incidentEdges, boundedSides, Finset.card_filter]
    exact Finset.sum_comm
  have hExtIndicator :
      (∑ edge ∈ finiteEdges hSimple, if edge ∈ externalEdges hSimple then 1 else 0) =
        (externalEdges hSimple).card := by
    have hFilter : (finiteEdges hSimple).filter (fun edge => edge ∈ externalEdges hSimple) =
        externalEdges hSimple := by
      ext edge
      exact Finset.mem_filter.trans ⟨And.right,
        fun he => ⟨externalEdges_subset_finiteEdges hSimple he,he⟩⟩
    rw [← Finset.card_filter, hFilter]
  rw [hSwap, ← hExtIndicator, ← Finset.sum_add_distrib]
  calc
    _ = ∑ edge ∈ finiteEdges hSimple, 2 := by
      apply Finset.sum_congr rfl
      intro edge he
      exact card_boundedSides_add_external (by omega) hSimple he
    _ = _ := by simp [card_finite_edges hSimple, Nat.mul_comm]

end FiniteEdgeIncidence
