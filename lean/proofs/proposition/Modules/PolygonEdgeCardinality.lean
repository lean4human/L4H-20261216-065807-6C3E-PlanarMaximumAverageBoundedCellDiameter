import ArrangementBoundaryGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace PolygonEdgeCardinality

open SweepDirections ArrangementVertices ArrangementPolygonEdges
open FiniteArrangementEdges FiniteEdgeIncidence ArrangementBoundaryGraph SimpleGraph

private theorem crossingPoint_vertex {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (T : CrossingIndex n) {s : Fin n → Bool}
    (h : crossingPoint hSimple T ∈ region605 a b s) :
    vertex605 (region605 a b s) (crossingPoint hSimple T) := by
  obtain ⟨i,j,hij,hT⟩ := Finset.card_eq_two.mp T.property
  exact (vertex_iff_two_active hSimple).mpr ⟨h,i,j,hij,
    crossingPoint_on_lines hSimple T i (by simp [hT]),
    crossingPoint_on_lines hSimple T j (by simp [hT])⟩

theorem card_incidentEdges_eq_vertex_card {n : ℕ} (hn : 2 ≤ n)
    {a : Forms605 2 n} {b : Fin n → ℝ} {s : Fin n → Bool}
    (hSimple : simple605 a b) (hb : bounded605 (region605 a b s)) :
    (incidentEdges hSimple s).card = Nat.card (Vertex (region605 a b s)) := by
  classical
  let P := region605 a b s
  let G := graph P
  let := finite_vertices hSimple s
  let := Fintype.ofFinite (Vertex P)
  obtain ⟨t,ht⟩ := SweepLeftCount.exists_unbounded_region a b
  obtain ⟨_,x,_,_,_,hx⟩ := exists_projection_separating_crossings (by omega) hSimple ht
  have hCross : Function.Injective (crossingPoint hSimple) :=
    fun _ _ he => hx (congrArg x he)
  have hIndex (e : incidentEdges hSimple s) :
      ∃ (T U : CrossingIndex n) (p q : Vertex P),
        e.val.2 = {T,U} ∧ e.val.1 ∈ T.val ∧ e.val.1 ∈ U.val ∧
        p.val = crossingPoint hSimple T ∧ q.val = crossingPoint hSimple U ∧ G.Adj p q := by
    obtain ⟨hFin,hIncident⟩ := Finset.mem_filter.mp e.property
    obtain ⟨T,U,u,_,hEnds,hT,hU,_,hAdj,hSide,_⟩ :=
      finite_edge_has_exactly_two_sides hn hSimple hFin
    have hp := hIncident T (by rw [hEnds]; simp)
    have hq := hIncident U (by rw [hEnds]; simp)
    exact ⟨T,U,⟨_,crossingPoint_vertex hSimple T hp⟩,⟨_,crossingPoint_vertex hSimple U hq⟩,
      hEnds,hT,hU,rfl,rfl,(hSide s ((hAdj s).mp ⟨hp,hq⟩)).2.1⟩
  choose left right p q hEnds hLeft hRight hp hq hAdj using hIndex
  let assign (e : incidentEdges hSimple s) : G.edgeSet :=
    ⟨s(p e, q e),hAdj e⟩
  have hInject : Function.Injective assign := by
    intro e f he
    have hMatch : p e = p f ∧ q e = q f ∨ p e = q f ∧ q e = p f :=
      Sym2.eq_iff.mp (congrArg Subtype.val he)
    have hKey (Te Ue Tf Uf : CrossingIndex n)
        (hTe : e.val.1 ∈ Te.val) (hUe : e.val.1 ∈ Ue.val)
        (hTf : f.val.1 ∈ Tf.val) (hUf : f.val.1 ∈ Uf.val)
        (hEq : Te = Tf) (hEq' : Ue = Uf)
        (hNe : crossingPoint hSimple Te ≠ crossingPoint hSimple Ue)
        (hEndsE : e.val.2 = {Te,Ue}) (hEndsF : f.val.2 = {Tf,Uf}) : e = f := by
      have hLine : e.val.1 = f.val.1 := by
        by_contra hDiff
        apply hNe
        apply sub_eq_zero.mp
        apply zero_of_two_kernels hSimple hDiff
        · rw [map_sub,crossingPoint_on_lines hSimple Te _ hTe,
            crossingPoint_on_lines hSimple Ue _ hUe,sub_self]
        · rw [map_sub,hEq,hEq',crossingPoint_on_lines hSimple Tf _ hTf,
            crossingPoint_on_lines hSimple Uf _ hUf,sub_self]
      apply Subtype.ext
      exact Prod.ext hLine (by rw [hEndsE,hEndsF,hEq,hEq'])
    have hNe : crossingPoint hSimple (left e) ≠ crossingPoint hSimple (right e) := by
      rw [← hp e,← hq e]
      exact (hAdj e : edge605 P (p e).val (q e).val).1
    rcases hMatch with ⟨hP,hQ⟩ | ⟨hP,hQ⟩
    · apply hKey _ _ _ _ (hLeft e) (hRight e) (hLeft f) (hRight f) _ _ hNe (hEnds e) (hEnds f)
      · exact hCross ((hp e).symm.trans ((congrArg Subtype.val hP).trans (hp f)))
      · exact hCross ((hq e).symm.trans ((congrArg Subtype.val hQ).trans (hq f)))
    · apply hKey _ _ _ _ (hLeft e) (hRight e) (hRight f) (hLeft f) _ _ hNe (hEnds e)
        ((hEnds f).trans (Finset.pair_comm _ _))
      · exact hCross ((hp e).symm.trans ((congrArg Subtype.val hP).trans (hq f)))
      · exact hCross ((hq e).symm.trans ((congrArg Subtype.val hQ).trans (hp f)))
  have hSurj : Function.Surjective assign := by
    intro e
    have hRep (z : Sym2 (Vertex P)) : ∃ u v, z = s(u,v) :=
      z.inductionOn (fun u v => ⟨u,v,rfl⟩)
    obtain ⟨u,v,he⟩ := hRep e.val
    have hEdge : edge605 P u.val v.val := by
      have he' := e.property
      rw [he] at he'
      exact he'
    obtain ⟨i,T,U,hInc,hU,hV⟩ :=
      (edge_iff_incident_crossings hn hSimple u.property v.property).mp hEdge
    let key : incidentEdges hSimple s := ⟨(i,{T,U}),hInc⟩
    have hSet : ({T,U} : Finset _) = {left key,right key} := hEnds key
    have hLeft' : left key = T ∨ left key = U := by
      have h : left key ∈ ({left key,right key} : Finset _) := by simp
      simpa [← hSet] using h
    have hRight' : right key = T ∨ right key = U := by
      have h : right key ∈ ({left key,right key} : Finset _) := by simp
      simpa [← hSet] using h
    have hKeyDistinct : left key ≠ right key := fun h =>
      (hAdj key : edge605 P (p key).val (q key).val).1
        ((hp key).trans ((congrArg (crossingPoint hSimple) h).trans (hq key).symm))
    refine ⟨key,Subtype.ext ?_⟩
    rw [he]
    apply Sym2.eq_iff.mpr
    have fromLeft {W : CrossingIndex n} {w : Vertex P}
        (h : left key = W) (hw : w.val = crossingPoint hSimple W) : p key = w :=
      Subtype.ext ((hp key).trans ((congrArg (crossingPoint hSimple) h).trans hw.symm))
    have fromRight {W : CrossingIndex n} {w : Vertex P}
        (h : right key = W) (hw : w.val = crossingPoint hSimple W) : q key = w :=
      Subtype.ext ((hq key).trans ((congrArg (crossingPoint hSimple) h).trans hw.symm))
    rcases hLeft' with hL | hL <;> rcases hRight' with hR | hR
    · exact (hKeyDistinct (hL.trans hR.symm)).elim
    · exact Or.inl ⟨fromLeft hL hU,fromRight hR hV⟩
    · exact Or.inr ⟨fromLeft hL hV,fromRight hR hU⟩
    · exact (hKeyDistinct (hL.trans hR.symm)).elim
  have hCard : (incidentEdges hSimple s).card = G.edgeFinset.card := by
    have h := Fintype.card_congr (Equiv.ofBijective assign ⟨hInject,hSurj⟩)
    rwa [Fintype.card_coe,G.card_edgeSet] at h
  have hDeg (p : Vertex P) : G.degree p = 2 := by
    rw [← G.ncard_neighborSet]
    exact degree_two hn hSimple hb p
  have hSum : 2 * Fintype.card (Vertex P) = 2 * G.edgeFinset.card := by
    calc
      _ = ∑ p : Vertex P, 2 := by simp [Nat.mul_comm]
      _ = ∑ p : Vertex P, G.degree p := Finset.sum_congr rfl (fun p _ => (hDeg p).symm)
      _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  rw [hCard]
  change G.edgeFinset.card = Nat.card (Vertex P)
  rw [Nat.card_eq_fintype_card]
  omega

end PolygonEdgeCardinality
