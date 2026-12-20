import ArrangementBoundary
import ArrangementPolygonDegree
import Mathlib.Combinatorics.SimpleGraph.Matching

namespace ArrangementBoundaryGraph

open SweepDirections SweepExposedSegment ArrangementVertices ArrangementSections
open ArrangementPolygonDegree ArrangementBoundary Set

abbrev Vertex (P : Set (E605 2)) := {p : E605 2 // vertex605 P p}

def graph (P : Set (E605 2)) : SimpleGraph (Vertex P) where
  Adj p q := edge605 P p.val q.val
  symm := ⟨fun _ _ h => edge_symm h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem finite_vertices {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (s : Fin n → Bool) : Finite (Vertex (region605 a b s)) := by
  classical
  have hIndex (p : Vertex (region605 a b s)) : ∃ T, p.val = crossingPoint hSimple T := by
    obtain ⟨_,i,j,hij,hi,hj⟩ := (vertex_iff_two_active hSimple).mp p.property
    let T : CrossingIndex n := ⟨{i,j},Finset.card_eq_two.mpr ⟨i,j,hij,rfl⟩⟩
    refine ⟨T,eq_crossingPoint hSimple T p.val (fun l hl => ?_)⟩
    change l ∈ ({i,j} : Finset (Fin n)) at hl
    simp only [Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> assumption
  choose index h using hIndex
  exact Finite.of_injective index (fun p q he => Subtype.ext ((h p).trans (he ▸ (h q).symm)))

theorem neighbors_eq_pair {n : ℕ} (hn : 2 ≤ n)
    {a : Forms605 2 n} {b : Fin n → ℝ} {s : Fin n → Bool}
    (hSimple : simple605 a b) (hb : bounded605 (region605 a b s))
    (p : Vertex (region605 a b s)) :
    ∃ q r : Vertex (region605 a b s), q ≠ r ∧ (graph (region605 a b s)).neighborSet p = {q,r} := by
  obtain ⟨q,r,hNe,h⟩ := vertex_has_two_neighbors hn hSimple hb p.property
  let q' : Vertex (region605 a b s) := ⟨q,((h q).mpr (Or.inl rfl)).1⟩
  let r' : Vertex (region605 a b s) := ⟨r,((h r).mpr (Or.inr rfl)).1⟩
  refine ⟨q',r',fun e => hNe (congrArg Subtype.val e),?_⟩
  ext w
  change edge605 (region605 a b s) p.val w.val ↔ w ∈ ({q',r'} : Set _)
  rw [Set.mem_insert_iff,Set.mem_singleton_iff]
  exact ⟨fun he => ((h w.val).mp ⟨w.property,he⟩).imp Subtype.ext Subtype.ext,
    fun he => ((h w.val).mpr (he.imp (congrArg Subtype.val) (congrArg Subtype.val))).2⟩

theorem degree_two {n : ℕ} (hn : 2 ≤ n)
    {a : Forms605 2 n} {b : Fin n → ℝ} {s : Fin n → Bool}
    (hSimple : simple605 a b) (hb : bounded605 (region605 a b s))
    (p : Vertex (region605 a b s)) :
    ((graph (region605 a b s)).neighborSet p).ncard = 2 := by
  obtain ⟨q,r,hNe,hPair⟩ := neighbors_eq_pair hn hSimple hb p
  rw [hPair, Set.ncard_pair hNe]

/-- The finite vertex graph inherits connectedness from the geometric
boundary. Distinct graph components would partition the boundary into
two disjoint finite unions of closed sections. -/
theorem graph_connected {n : ℕ} (hn : 2 ≤ n)
    {a : Forms605 2 n} {b : Fin n → ℝ} {s : Fin n → Bool}
    (hSimple : simple605 a b) (hCell : s ∈ cells605 a b) :
    (graph (region605 a b s)).Connected := by
  classical
  obtain ⟨⟨x,hx⟩,hb⟩ := (Finset.mem_filter.mp hCell).2
  let P := region605 a b s
  let G := graph P
  let sectionOn := lineSection a b s
  have hB := boundary_isPathConnected (by omega) hb hx
  have hSectionReach (i : Fin n) (p q : Vertex P) (hp : p.val ∈ sectionOn i)
      (hq : q.val ∈ sectionOn i) : G.Reachable p q := by
    by_cases he : p = q
    · subst q
      exact SimpleGraph.Reachable.rfl
    obtain ⟨r,_,_,hEdge,hUnique⟩ := exists_neighbor_on_active_line hn hSimple hb p.property hp.2
    have eq : q.val = r := hUnique q.val q.property hq.2 (fun e => he (Subtype.ext e).symm)
    exact SimpleGraph.Adj.reachable (show G.Adj p q by
      change edge605 P p.val q.val
      rwa [eq])
  have hBoundaryVertex (p : Vertex P) : ∃ i, p.val ∈ sectionOn i := by
    obtain ⟨hp,i,j,hij,hi,hj⟩ := (vertex_iff_two_active hSimple).mp p.property
    exact ⟨i,hp,hi⟩
  obtain ⟨y,hy⟩ := hB.nonempty
  obtain ⟨i,hyI⟩ := mem_iUnion.mp hy
  obtain ⟨z,_,_,_,_,hz,_,_⟩ := lineSection_has_vertex_endpoints hn hSimple hb hyI
  let base : Vertex P := ⟨z,hz⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable G).mpr
  refine ⟨base,fun q => ?_⟩
  by_contra hNot
  let reachable (i : Fin n) : Prop := ∃ v : Vertex P, v.val ∈ sectionOn i ∧ G.Reachable base v
  let yes := ⋃ i : {i // reachable i}, sectionOn i.val
  let no := ⋃ i : {i // ¬ reachable i}, sectionOn i.val
  have hYes : IsClosed yes := isClosed_iUnion_of_finite
    (fun i => (isCompact_lineSection hb i.val).isClosed)
  have hNo : IsClosed no := isClosed_iUnion_of_finite
    (fun i => (isCompact_lineSection hb i.val).isClosed)
  have hCover : boundary a b s ⊆ yes ∪ no := by
    intro r hr
    obtain ⟨j,hj⟩ := mem_iUnion.mp hr
    by_cases h : reachable j
    · exact Or.inl (mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩)
  have hyYes : (boundary a b s ∩ yes).Nonempty := by
    obtain ⟨j,hj⟩ := hBoundaryVertex base
    have h : reachable j := ⟨base,hj,SimpleGraph.Reachable.rfl⟩
    exact ⟨base.val,mem_iUnion.mpr ⟨j,hj⟩,mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩⟩
  have hqNo : (boundary a b s ∩ no).Nonempty := by
    obtain ⟨j,hj⟩ := hBoundaryVertex q
    have h : ¬ reachable j := by
      rintro ⟨p,hp,hr⟩
      exact hNot (hr.trans (hSectionReach j p q hp hj))
    exact ⟨q.val,mem_iUnion.mpr ⟨j,hj⟩,mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩⟩
  obtain ⟨r,_,hrY,hrN⟩ := (isPreconnected_closed_iff.mp hB.isConnected.isPreconnected) yes no hYes hNo
    hCover hyYes hqNo
  obtain ⟨i,hi⟩ := mem_iUnion.mp hrY
  obtain ⟨j,hj⟩ := mem_iUnion.mp hrN
  have hNe : i.val ≠ j.val := fun e => j.property (e ▸ i.property)
  let v : Vertex P := ⟨r,vertex_of_two_active_lines hSimple hNe hi.1 hi.2 hj.2⟩
  obtain ⟨p,hp,hr⟩ := i.property
  exact j.property ⟨v,hj,hr.trans (hSectionReach i.val p v hp hi)⟩

/-- The region's finite graph has a cycle through every vertex. -/
theorem exists_spanning_cycle {n : ℕ} (hn : 2 ≤ n)
    {a : Forms605 2 n} {b : Fin n → ℝ} {s : Fin n → Bool}
    (hSimple : simple605 a b) (hCell : s ∈ cells605 a b) :
    ∃ (p : Vertex (region605 a b s)) (w : (graph (region605 a b s)).Walk p p),
      w.IsCycle ∧ w.toSubgraph.verts = Set.univ := by
  classical
  let P := region605 a b s
  let G := graph P
  let := finite_vertices hSimple s
  have hb := (Finset.mem_filter.mp hCell).2.2
  have hConn : G.Connected := graph_connected hn hSimple hCell
  obtain ⟨p⟩ := hConn.nonempty
  let component := G.connectedComponentMk p
  have hAll : component.supp = Set.univ := by
    ext q
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, component,
      SimpleGraph.ConnectedComponent.eq, Set.mem_univ, iff_true]
    exact hConn.preconnected _ _
  have hCycles : G.IsCycles := fun {v} _ => degree_two hn hSimple hb v
  have hSome : (G.neighborSet p).Nonempty := by
    obtain ⟨q,r,_,he⟩ := neighbors_eq_pair hn hSimple hb p
    exact ⟨q,he.symm ▸ Set.mem_insert _ _⟩
  have hp : p ∈ component.supp := by rw [hAll]; trivial
  obtain ⟨w,hCycle,hVerts⟩ := hCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hp hSome
  exact ⟨p,w,hCycle,hVerts.trans hAll⟩

end ArrangementBoundaryGraph
