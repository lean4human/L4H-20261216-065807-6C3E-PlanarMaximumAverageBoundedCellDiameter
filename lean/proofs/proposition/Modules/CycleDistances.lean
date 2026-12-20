import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Girth

namespace CycleDistances

open SimpleGraph

theorem cycle_length_eq_card_of_spanning {V : Type*} [Finite V] {G : SimpleGraph V} {v : V}
    {w : G.Walk v v} (hw : w.IsCycle) (hSpanning : w.toSubgraph.verts = Set.univ) :
    w.length = Nat.card V := by
  classical
  let label (i : Fin w.length) := w.getVert i.val
  have hInj : Function.Injective label := by
    intro i j he
    apply Fin.ext
    exact hw.getVert_injOn' (show i.val ≤ w.length - 1 by omega)
      (show j.val ≤ w.length - 1 by omega) he
  have hSurj : Function.Surjective label := by
    intro u
    have hu : u ∈ w.toSubgraph.verts := by rw [hSpanning]; trivial
    obtain ⟨k,hk,hLe⟩ := Walk.mem_support_iff_exists_getVert.mp (w.mem_verts_toSubgraph.mp hu)
    rcases hLe.eq_or_lt with he | hlt
    · refine ⟨⟨0,by have := hw.three_le_length; omega⟩,?_⟩
      change w.getVert 0 = u
      simpa [he] using hk
    · exact ⟨⟨k,hlt⟩,hk⟩
  simpa using Nat.card_congr (Equiv.ofBijective label ⟨hInj,hSurj⟩)

theorem cycle_is_spanning {V : Type*} [Finite V] {G : SimpleGraph V}
    (hConn : G.Connected) (hCycles : G.IsCycles) {v : V}
    {w : G.Walk v v} (hw : w.IsCycle) : w.toSubgraph.verts = Set.univ := by
  classical
  let : G.LocallyFinite := fun _ => Fintype.ofFinite _
  have closed {x y : V} (hx : x ∈ w.toSubgraph.verts) (hxy : G.Adj x y) :
      y ∈ w.toSubgraph.verts :=
    w.toSubgraph.edge_vert ((hw.adj_toSubgraph_iff_of_isCycles hCycles hx y).mpr hxy).symm
  have hWalk {x y : V} (p : G.Walk x y) (hx : x ∈ w.toSubgraph.verts) :
      y ∈ w.toSubgraph.verts := by
    induction p with
    | nil => exact hx
    | cons he _ ih => exact ih (closed hx he)
  apply Set.eq_univ_of_forall
  intro u
  obtain ⟨path⟩ := hConn.preconnected v u
  have hv : v ∈ w.support := by simp
  exact hWalk path (w.mem_verts_toSubgraph.mpr hv)

theorem distances_of_spanning_cycle {V : Type*} [Finite V] {G : SimpleGraph V}
    (hConn : G.Connected) (hCycles : G.IsCycles)
    {base : V} {w : G.Walk base base} (hw : w.IsCycle) :
    (∀ u v, G.dist u v ≤ Nat.card V / 2) ∧
      ∃ u v, G.dist u v = Nat.card V / 2 := by
  classical
  have hSpanning := cycle_is_spanning hConn hCycles hw
  have hLength := cycle_length_eq_card_of_spanning hw hSpanning
  have hSupport (u : V) : u ∈ w.support := by
    apply w.mem_verts_toSubgraph.mp
    rw [hSpanning]
    trivial
  have hUpper (u v : V) : G.dist u v ≤ Nat.card V / 2 := by
    let c := w.rotate u (hSupport u)
    have hv : v ∈ c.support := (Walk.mem_support_rotate_iff _ _ _).mpr (hSupport v)
    let left := c.takeUntil v hv
    let right := c.dropUntil v hv
    have hSum : left.length + right.length = Nat.card V := by
      rw [← Walk.length_append, show left.append right = c from c.take_spec hv,
        Walk.length_rotate,hLength]
    have hL := G.dist_le left
    have hR := G.dist_le right.reverse
    simp only [Walk.length_reverse] at hR
    omega
  refine ⟨hUpper,base,w.getVert (w.length/2),?_⟩
  apply le_antisymm (hUpper _ _)
  rw [← hLength]
  by_contra! hShort
  let half := w.length / 2
  change G.dist base (w.getVert half) < half at hShort
  have hHalf : half < w.length := by have := hw.three_le_length; omega
  let arc := w.take half
  obtain ⟨p,hp,hLen⟩ := arc.reachable.exists_path_of_dist
  have hArc : arc.IsPath := hw.isPath_take hHalf
  have hArcLen : arc.length = half := by simp [arc, Walk.take_length, hHalf.le]
  have hDifferent : p ≠ arc := by
    intro he
    rw [he,hArcLen] at hLen
    exact (not_lt_of_ge hLen.le) hShort
  obtain ⟨v,_,_,c,hCycle,hLe⟩ := hp.exists_isCycle_length_le_add_of_ne hArc hDifferent
  have hc := cycle_length_eq_card_of_spanning hCycle (cycle_is_spanning hConn hCycles hCycle)
  omega

end CycleDistances
