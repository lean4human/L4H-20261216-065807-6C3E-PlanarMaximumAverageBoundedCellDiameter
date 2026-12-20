import ArrangementSections
import ArrangementPolygonEdges

namespace ArrangementPolygonDegree

open SweepDirections SweepExposedSegment ArrangementVertices ArrangementSections ArrangementPolygonEdges

theorem edge_symm {P : Set (E605 2)} {p q : E605 2} (he : edge605 P p q) : edge605 P q p := by
  obtain ⟨hne,L,hL,hMax,hFace⟩ := he
  refine ⟨hne.symm,L,hL.symm,fun r hr => hL.symm ▸ hMax r hr,fun r hr he => ?_⟩
  obtain ⟨u,hu,hu',h⟩ := hFace r hr (he.trans hL)
  refine ⟨1-u,by linarith,by linarith,?_⟩
  rw [h]
  module

theorem vertex_on_section_eq_endpoint {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {s : Fin n → Bool} {i : Fin n} {p q r : E605 2}
    (hp : p ∈ lineSection a b s i) (hq : q ∈ lineSection a b s i) (hne : p ≠ q)
    (hr : vertex605 (region605 a b s) r)
    (hSection : lineSection a b s i = {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = interpolate p q t})
    (hi : a i r = b i) : r = p ∨ r = q := by
  have hm : r ∈ lineSection a b s i := ⟨hr.1,hi⟩
  rw [hSection] at hm
  obtain ⟨t,h0,h1,he⟩ := hm
  rcases h0.eq_or_lt with e0 | h0
  · exact Or.inl (by simp [he,← e0,interpolate])
  rcases h1.eq_or_lt with e1 | h1
  · exact Or.inr (by simp [he,e1,interpolate])
  exfalso
  obtain ⟨_,j,k,hjk,hJ,hK⟩ := (vertex_iff_two_active hSimple).mp hr
  have hOther : ∃ l, i ≠ l ∧ a l r = b l := by
    by_cases e : i = j
    · exact ⟨k,e.trans_ne hjk,hK⟩
    · exact ⟨j,e,hJ⟩
  obtain ⟨l,hil,hL⟩ := hOther
  rw [he] at hL
  obtain ⟨hP,hQ⟩ := endpoints_active_of_interior_active hp.1 hq.1 h0 h1 hL
  apply hne
  apply sub_eq_zero.mp
  apply zero_of_two_kernels hSimple hil
  · rw [map_sub,hp.2,hq.2,sub_self]
  · rw [map_sub,hP,hQ,sub_self]

/-- Through a vertex, each active line gives a single neighboring vertex. -/
theorem exists_neighbor_on_active_line {n : ℕ} (hn : 2 ≤ n)
    {a : Forms605 2 n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    {s : Fin n → Bool} (hb : bounded605 (region605 a b s)) {i : Fin n} {p : E605 2}
    (hp : vertex605 (region605 a b s) p) (hi : a i p = b i) :
    ∃ q : E605 2, vertex605 (region605 a b s) q ∧ a i q = b i ∧ edge605 (region605 a b s) p q ∧
      ∀ r, vertex605 (region605 a b s) r → a i r = b i → r ≠ p → r = q := by
  obtain ⟨u,v,hn',hu,hv,huV,hvV,hSec⟩ :=
    lineSection_has_vertex_endpoints hn hSimple hb (show p ∈ lineSection a b s i from ⟨hp.1,hi⟩)
  have hEdge := edge_of_lineSection_segment hn' hu hv hSec
  have hEnd (r : E605 2) (hr : vertex605 (region605 a b s) r) (he : a i r = b i) :
      r = u ∨ r = v := vertex_on_section_eq_endpoint hSimple hu hv hn' hr hSec he
  rcases hEnd p hp hi with rfl | rfl
  · exact ⟨v,hvV,hv.2,hEdge,fun r hr he hne => (hEnd r hr he).resolve_left hne⟩
  · exact ⟨u,huV,hu.2,edge_symm hEdge,fun r hr he hne => (hEnd r hr he).resolve_right hne⟩

/-- Every vertex of a bounded cell has exactly two distinct neighbors. -/
theorem vertex_has_two_neighbors {n : ℕ} (hn : 2 ≤ n)
    {a : Forms605 2 n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    {s : Fin n → Bool} (hb : bounded605 (region605 a b s)) {p : E605 2}
    (hp : vertex605 (region605 a b s) p) :
    ∃ q r : E605 2, q ≠ r ∧
      ∀ w, vertex605 (region605 a b s) w ∧ edge605 (region605 a b s) p w ↔ w = q ∨ w = r := by
  obtain ⟨_,i,j,hij,hI,hJ⟩ := (vertex_iff_two_active hSimple).mp hp
  obtain ⟨q,hq,hQi,hPQ,hUniqueI⟩ := exists_neighbor_on_active_line hn hSimple hb hp hI
  obtain ⟨r,hr,hRj,hPR,hUniqueJ⟩ := exists_neighbor_on_active_line hn hSimple hb hp hJ
  have hQR : q ≠ r := by
    intro he
    apply hPQ.1
    apply sub_eq_zero.mp
    apply zero_of_two_kernels hSimple hij
    · rw [map_sub,hI,hQi,sub_self]
    · rw [map_sub,hJ,he,hRj,sub_self]
  refine ⟨q,r,hQR,fun w => ?_⟩
  constructor
  · rintro ⟨hw,he⟩
    obtain ⟨k,hk⟩ := midpoint_active_of_edge hSimple hp hw.1 he
    obtain ⟨hP,hW⟩ := endpoints_active_of_interior_active hp.1 hw.1
      (t := 1/2) (by norm_num) (by norm_num) hk
    rcases active_eq_of_two_active hSimple hij hI hJ hP with rfl | rfl
    · exact Or.inl (hUniqueI w hw hW he.1.symm)
    · exact Or.inr (hUniqueJ w hw hW he.1.symm)
  · rintro (rfl | rfl)
    · exact ⟨hq,hPQ⟩
    · exact ⟨hr,hPR⟩

end ArrangementPolygonDegree
