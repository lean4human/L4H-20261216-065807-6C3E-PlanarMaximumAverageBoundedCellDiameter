import ArrangementMeanDiameterUpper

namespace ArrangementActiveSides

open SweepDirections SweepExposedSegment ArrangementSections ArrangementPolygonEdges
open FiniteArrangementEdges FiniteEdgeIncidence

theorem exists_incident_edge_on_active_line {n : ℕ} (hn : 2 ≤ n)
    {a : Forms605 2 n} {b : Fin n → ℝ} {s : Fin n → Bool}
    (hSimple : simple605 a b) (hb : bounded605 (region605 a b s)) {i : Fin n}
    (hi : (lineSection a b s i).Nonempty) :
    ∃ edge ∈ incidentEdges hSimple s, edge.1 = i := by
  classical
  obtain ⟨x,hx⟩ := hi
  obtain ⟨p,q,hNe,hp,hq,hpV,hqV,hSec⟩ := lineSection_has_vertex_endpoints hn hSimple hb hx
  obtain ⟨j,T,U,hEdge,hT,hU⟩ := (edge_iff_incident_crossings hn hSimple hpV hqV).mp
    (edge_of_lineSection_segment hNe hp hq hSec)
  have hFinite : (j,{T,U}) ∈ finiteEdges hSimple := (Finset.mem_filter.mp hEdge).1
  obtain ⟨T',U',_,hKey,hT',hU',_⟩ := (Finset.mem_filter.mp hFinite).2
  have support {V : CrossingIndex n} (hV : V ∈ ({T,U} : Finset (CrossingIndex n))) :
      j ∈ V.val := by
    change ({T,U} : Finset (CrossingIndex n)) = {T',U'} at hKey
    rw [hKey] at hV
    simp only [Finset.mem_insert,Finset.mem_singleton] at hV
    rcases hV with rfl | rfl <;> assumption
  have hjP : a j p = b j := hT ▸ crossingPoint_on_lines hSimple T j (support (by simp))
  have hjQ : a j q = b j := hU ▸ crossingPoint_on_lines hSimple U j (support (by simp))
  refine ⟨(j,{T,U}),hEdge,?_⟩
  by_contra hji
  apply hNe
  apply sub_eq_zero.mp
  apply zero_of_two_kernels hSimple hji
  · rw [map_sub,hjP,hjQ,sub_self]
  · rw [map_sub,hp.2,hq.2,sub_self]

/-- Counting any distinct active lines gives a lower bound on the
number of sides of a bounded cell. -/
theorem active_lines_le_edges {n : ℕ} (hn : 2 ≤ n)
    {a : Forms605 2 n} {b : Fin n → ℝ} {s : Fin n → Bool}
    (hSimple : simple605 a b) (hb : bounded605 (region605 a b s))
    (lines : Finset (Fin n)) (hActive : ∀ i ∈ lines, (lineSection a b s i).Nonempty) :
    lines.card ≤ (incidentEdges hSimple s).card := by
  classical
  have hSub : lines ⊆ (incidentEdges hSimple s).image Prod.fst := by
    intro i hi
    obtain ⟨edge,hEdge,hEq⟩ := exists_incident_edge_on_active_line hn hSimple hb (hActive i hi)
    exact Finset.mem_image.mpr ⟨edge,hEdge,hEq⟩
  exact (Finset.card_le_card hSub).trans Finset.card_image_le

end ArrangementActiveSides
