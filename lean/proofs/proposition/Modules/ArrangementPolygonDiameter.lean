import PolygonEdgeCardinality
import CycleDistances

namespace ArrangementPolygonDiameter

open ArrangementBoundaryGraph FiniteEdgeIncidence SimpleGraph

private theorem walk_of_steps {V : Type*} (G : SimpleGraph V) (path : ℕ → V)
    (r : ℕ) (hPath : ∀ i < r, G.Adj (path i) (path (i+1))) :
    ∃ w : G.Walk (path 0) (path r), w.length = r := by
  induction r with
  | zero => exact ⟨.nil,rfl⟩
  | succ r ih =>
    obtain ⟨w,hw⟩ := ih (fun i hi => hPath i (by omega))
    exact ⟨w.concat (hPath r (by omega)),by simp [hw]⟩

/-- A bounded cell has frozen diameter equal to half of its edge count,
rounded down. -/
theorem diameter_eq_half_incidentEdges {n : ℕ} (hn : 2 ≤ n)
    {a : Forms605 2 n} {b : Fin n → ℝ} {s : Fin n → Bool} (hSimple : simple605 a b)
    (hCell : s ∈ cells605 a b) :
    diam605 (region605 a b s) = (incidentEdges hSimple s).card / 2 := by
  classical
  let P := region605 a b s
  let G := graph P
  let := finite_vertices hSimple s
  have hb := (Finset.mem_filter.mp hCell).2.2
  have hConn : G.Connected := graph_connected hn hSimple hCell
  have hCycles : G.IsCycles := fun {v} _ => degree_two hn hSimple hb v
  obtain ⟨base,w,hCycle,_⟩ := exists_spanning_cycle hn hSimple hCell
  have hDistances := CycleDistances.distances_of_spanning_cycle hConn hCycles hCycle
  let cap := Nat.card (Vertex P) / 2
  have hCard : (incidentEdges hSimple s).card = Nat.card (Vertex P) :=
    PolygonEdgeCardinality.card_incidentEdges_eq_vertex_card hn hSimple hb
  let bounds : Set ℕ := {k | ∀ x y, vertex605 P x → vertex605 P y →
      ∃ r : ℕ, r ≤ k ∧ ∃ w : ℕ → E605 2, w 0 = x ∧ w r = y ∧
        (∀ j ≤ r, vertex605 P (w j)) ∧ ∀ j < r, edge605 P (w j) (w (j+1))}
  have hCap : cap ∈ bounds := by
    intro x y hx hy
    let v : Vertex P := ⟨x,hx⟩
    let u : Vertex P := ⟨y,hy⟩
    obtain ⟨w,hw⟩ := (hConn.preconnected v u).exists_walk_length_eq_dist
    refine ⟨w.length,hw.symm ▸ hDistances.1 v u,fun i => (w.getVert i).val,?_,?_,?_,?_⟩
    · simp [v]
    · simp [u]
    · exact fun i _ => (w.getVert i).property
    · exact fun i hi => w.adj_getVert_succ hi
  have hLower (k : ℕ) (hk : k ∈ bounds) : cap ≤ k := by
    obtain ⟨u,v,hd⟩ := hDistances.2
    obtain ⟨r,hr,w,h0,hR,hV,hE⟩ := hk u.val v.val u.property v.property
    let path (i : ℕ) : Vertex P := if hi : i ≤ r then ⟨w i,hV i hi⟩ else v
    have hStart : path 0 = u := by
      apply Subtype.ext
      simp [path,h0]
    have hEnd : path r = v := by
      apply Subtype.ext
      simp [path,hR]
    have hEdges (i : ℕ) (hi : i < r) : G.Adj (path i) (path (i+1)) := by
      change edge605 P (path i).val (path (i+1)).val
      simp only [path, dite_eq_left hi.le, dite_eq_left (Nat.succ_le_of_lt hi)]
      exact hE i hi
    obtain ⟨W,hLen⟩ := walk_of_steps G path r hEdges
    have hDist := G.dist_le W
    rw [hLen,hStart,hEnd,hd] at hDist
    exact hDist.trans hr
  rw [hCard]
  change sInf bounds = cap
  exact le_antisymm (Nat.sInf_le hCap) (hLower _ (Nat.sInf_mem ⟨cap,hCap⟩))

end ArrangementPolygonDiameter
