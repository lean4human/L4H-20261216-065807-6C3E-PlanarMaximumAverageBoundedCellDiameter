import ArrangementPolygonDiameter
import SweepArrangementCellCount
import TriangleCells

namespace ArrangementMeanDiameterUpper

open SweepLeftCount FiniteEdgeIncidence ArrangementPolygonDiameter
open ArrangementBoundaryGraph TriangleCrossingForms

theorem three_le_incidentEdges {n : ℕ} (hn : 2 ≤ n)
    {a : Forms605 2 n} {b : Fin n → ℝ} {s : Fin n → Bool} (hSimple : simple605 a b)
    (hs : s ∈ cells605 a b) : 3 ≤ (incidentEdges hSimple s).card := by
  classical
  let := finite_vertices hSimple s
  obtain ⟨_,w,hw,hSpanning⟩ := exists_spanning_cycle hn hSimple hs
  have hLength := CycleDistances.cycle_length_eq_card_of_spanning hw hSpanning
  have hCard := PolygonEdgeCardinality.card_incidentEdges_eq_vertex_card hn hSimple
    (Finset.mem_filter.mp hs).2.2
  rw [hCard,← hLength]
  exact hw.three_le_length

private theorem odd_count_ge {g : ℕ}
    {a : Forms605 2 (g + 2)} {b : Fin (g + 2) → ℝ} (hSimple : simple605 a b) :
    g ≤ ((cells605 a b).filter fun s => (incidentEdges hSimple s).card % 2 = 1).card := by
  classical
  let odd := (cells605 a b).filter fun s => (incidentEdges hSimple s).card % 2 = 1
  have hSub : {s | s ∈ cells605 a b ∧ ∃ T, TriangleCellOn a b s T} ⊆ (odd : Set _) := by
    rintro s ⟨hs,T,_,_,_,_,_,_,_,_,hTriangle⟩
    apply Finset.mem_filter.mpr
    have hSides := three_le_incidentEdges (by omega) hSimple hs
    have hDiam := diameter_eq_half_incidentEdges (by omega) hSimple hs
    rw [hTriangle] at hDiam
    exact ⟨hs,by omega⟩
  have h := (triangular_cells_ncard_ge hSimple).trans (Set.ncard_mono hSub)
  rwa [Set.ncard_coe_finset] at h

theorem diameter_sum_add_ceiling_le {g : ℕ} (hg : 2 ≤ g)
    {a : Forms605 2 (g + 2)} {b : Fin (g + 2) → ℝ} (hSimple : simple605 a b) :
    (∑ s ∈ cells605 a b, diam605 (region605 a b s)) + (g + 3) / 2 ≤ (g + 1) * g := by
  classical
  let D := ∑ s ∈ cells605 a b, diam605 (region605 a b s)
  let O := ((cells605 a b).filter fun s => (incidentEdges hSimple s).card % 2 = 1).card
  let E := (externalEdges hSimple).card
  have hPair : 2 * D + O = ∑ s ∈ cells605 a b, (incidentEdges hSimple s).card := by
    dsimp only [D,O]
    rw [Finset.mul_sum, Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    rw [diameter_eq_half_incidentEdges (by omega) hSimple hs]
    by_cases he : (incidentEdges hSimple s).card % 2 = 1
    · rw [ite_eq_left he]
      omega
    · rw [ite_eq_right he]
      omega
  have hInc := sum_incidentEdges_add_external hSimple
  change (∑ s ∈ cells605 a b, (incidentEdges hSimple s).card) + E = 2 * ((g+2)*g) at hInc
  rw [← hPair] at hInc
  have hO : g ≤ O := odd_count_ge hSimple
  have hE : 2 * (g+1) ≤ E := SweepOppositePairs.exterior_edges_ge_twice_lines_sub_one hg hSimple
  have hProduct : (g+2)*g = (g+1)*g+g := by ring
  rw [hProduct] at hInc
  change D + (g+3)/2 ≤ (g+1)*g
  omega

theorem average_diameter_le_aux {g : ℕ} (hg : 2 ≤ g)
    {a : Forms605 2 (g + 2)} {b : Fin (g + 2) → ℝ} (hSimple : simple605 a b) :
    avg605 a b ≤ 2 - 2 * (((g+3)/2 : ℕ) : ℝ) / (((g : ℝ)+1)*g) := by
  classical
  let D := ∑ s ∈ cells605 a b, diam605 (region605 a b s)
  let I := (cells605 a b).card
  have hNat : 2 * I = (g+1)*g := by
    change 2 * (cells605 a b).card = _
    rw [SweepArrangementCellCount.card_bounded_cells hSimple, Nat.mul_comm 2]
    simpa using (Nat.add_one_mul_choose_eq g 1).symm
  have hI : 0 < (I : ℝ) := by
    have hg0 : 0 < g := by omega
    have hp : 0 < (g+1)*g := Nat.mul_pos (Nat.succ_pos g) hg0
    have hi : 0 < I := by omega
    exact_mod_cast hi
  have hReal : 2 * (I : ℝ) = ((g : ℝ)+1)*g := by exact_mod_cast hNat
  have hSum : (D : ℝ) + (((g+3)/2 : ℕ) : ℝ) ≤ ((g : ℝ)+1)*g := by
    exact_mod_cast diameter_sum_add_ceiling_le hg hSimple
  have hAvg : avg605 a b = (D : ℝ) / (I : ℝ) := by
    unfold avg605 D I
    simp only [Nat.cast_sum]
  rw [hAvg,← hReal]
  rw [div_le_iff₀ hI]
  have hCancel : (2 * (((g+3)/2 : ℕ) : ℝ) / (2 * (I : ℝ))) * I =
      (((g+3)/2 : ℕ) : ℝ) := by field_simp [hI.ne']
  rw [sub_mul,hCancel]
  linarith

/-- Universal upper bound in the exact expression of the frozen target. -/
theorem average_diameter_le (n : ℕ) (hn : 4 ≤ n)
    (a : Forms605 2 n) (b : Fin n → ℝ) (hSimple : simple605 a b) :
    avg605 a b ≤ 2 - 2 * (((n+1)/2 : ℕ) : ℝ) / (((n : ℝ)-1)*(n-2)) := by
  obtain ⟨g, hg, he⟩ : ∃ g : ℕ, 2 ≤ g ∧ n = g + 2 := ⟨n-2, by omega, by omega⟩
  subst n
  have hFirst : (((g+2 : ℕ) : ℝ)-1) * (((g+2 : ℕ) : ℝ)-2) = ((g : ℝ)+1)*g := by
    push_cast
    ring
  rw [hFirst,show g + 2 + 1 = g + 3 by omega]
  exact average_diameter_le_aux hg hSimple

end ArrangementMeanDiameterUpper
