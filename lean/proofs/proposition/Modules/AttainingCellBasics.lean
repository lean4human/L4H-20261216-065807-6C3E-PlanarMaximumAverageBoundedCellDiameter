import AttainingArrangement

namespace AttainingArrangement

open SweepExposedSegment ArrangementActiveSides ArrangementPolygonDiameter

theorem level_eq_square (k x : ℝ) : level k x = x^2 - 3*x - (k-x)^2 := by
  unfold level
  ring

def topSigns (m : ℕ) : Fin (m+1) → Bool := Fin.cases true (fun _ => false)

def intervalSigns {m : ℕ} (left right : Fin m) : Fin (m+1) → Bool :=
  Fin.cases true (fun i => decide (left ≤ i ∧ i ≤ right))

theorem interval_region_iff {m : ℕ} (left right : Fin m) (p : Point) :
    p ∈ region605 (form m) (offset m) (intervalSigns left right) ↔
      p 1 ≤ ceiling m ∧ ∀ i : Fin m,
        if left ≤ i ∧ i ≤ right then p 1 ≤ level (label i) (p 0) else level (label i) (p 0) ≤ p 1 := by
  rw [region_iff_height]
  constructor
  · intro h
    refine ⟨?_,fun i => ?_⟩
    · simpa [intervalSigns] using h 0
    · simpa [intervalSigns] using h i.succ
  · rintro ⟨h0,h⟩ i
    induction i using Fin.cases
    · simpa [intervalSigns] using h0
    · simpa [intervalSigns] using h _

theorem interval_strict_iff {m : ℕ} (left right : Fin m) (p : Point) :
    (∀ i, if intervalSigns left right i then form m i p < offset m i else offset m i < form m i p) ↔
      p 1 < ceiling m ∧ ∀ i : Fin m,
        if left ≤ i ∧ i ≤ right then p 1 < level (label i) (p 0) else level (label i) (p 0) < p 1 := by
  rw [strict_iff_height]
  constructor
  · intro h
    refine ⟨?_,fun i => ?_⟩
    · simpa [intervalSigns] using h 0
    · simpa [intervalSigns] using h i.succ
  · rintro ⟨h0,h⟩ i
    induction i using Fin.cases
    · simpa [intervalSigns] using h0
    · simpa [intervalSigns] using h _

theorem bounded_of_x_bounds {m : ℕ} {s : Fin (m+1) → Bool}
    (low high k : ℝ)
    (hBox : ∀ p ∈ region605 (form m) (offset m) s,
      low ≤ p 0 ∧ p 0 ≤ high ∧ level k (p 0) ≤ p 1 ∧ p 1 ≤ ceiling m) :
    bounded605 (region605 (form m) (offset m) s) := by
  let X := |low| + |high|
  let Y := |2*k-3| * X + k^2 + |ceiling m|
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y,X]; positivity
  refine ⟨X+Y,fun p hp j => ?_⟩
  obtain ⟨hLo,hHi,hYlo,hYhi⟩ := hBox p hp
  have hx : |p 0| ≤ X := by
    apply abs_le.mpr
    dsimp [X]
    exact ⟨by linarith [abs_nonneg high,neg_abs_le low],by linarith [abs_nonneg low,le_abs_self high]⟩
  have hy : |p 1| ≤ Y := by
    apply abs_le.mpr
    have hAbs : |(2*k-3)*(p 0)| ≤ |2*k-3| * X := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    have hLower := neg_abs_le ((2*k-3)*(p 0))
    unfold level at hYlo
    dsimp [Y]
    exact ⟨by linarith [abs_nonneg (ceiling m)],by
      linarith [le_abs_self (ceiling m),mul_nonneg (abs_nonneg (2*k-3)) hX,sq_nonneg k]⟩
  fin_cases j
  · exact hx.trans (le_add_of_nonneg_right hY)
  · exact hy.trans (le_add_of_nonneg_left hX)

theorem top_region_iff {m : ℕ} (p : Point) :
    p ∈ region605 (form m) (offset m) (topSigns m) ↔
      p 1 ≤ ceiling m ∧ ∀ i : Fin m, level (label i) (p 0) ≤ p 1 := by
  rw [region_iff_height]
  constructor
  · intro h
    exact ⟨by simpa [topSigns] using h 0,fun i => by simpa [topSigns] using h i.succ⟩
  · rintro ⟨h0,h⟩ i
    induction i using Fin.cases
    · simpa [topSigns] using h0
    · simpa [topSigns] using h _

theorem top_cell {m : ℕ} (hm : 3 ≤ m) :
    topSigns m ∈ cells605 (form m) (offset m) := by
  classical
  have hmReal : (3 : ℝ) ≤ m := by exact_mod_cast hm
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_,?_⟩
  · refine ⟨![0,0],(strict_iff_height _ _).mpr (fun i => ?_)⟩
    induction i using Fin.cases
    · simp [topSigns,ceiling]
      positivity
    · simp [topSigns,level]
      nlinarith [sq_pos_of_pos (label_pos ‹Fin m›)]
  · let first : Fin m := ⟨0,by omega⟩
    let last : Fin m := ⟨m-1,by omega⟩
    have hFirst : label first = 1 := by simp [label,first]
    have hLast : label last = m := by
      have he : m-1+1=m := by omega
      unfold label last
      exact_mod_cast he
    apply bounded_of_x_bounds (-(ceiling m+1)) ((m : ℝ)^2+ceiling m) 1
    intro p hp
    have h := (top_region_iff p).mp hp
    have hL := h.2 first
    have hR := h.2 last
    rw [hFirst] at hL
    rw [hLast] at hR
    refine ⟨?_,?_,hL,h.1⟩
    · unfold level at hL
      linarith [h.1]
    · by_cases hX : 0 ≤ p 0
      · unfold level at hR
        nlinarith [mul_nonneg (show 0 ≤ 2*(m : ℝ)-4 by linarith) hX,h.1]
      · have hpH : 0 ≤ (m : ℝ)^2+ceiling m := by unfold ceiling; positivity
        linarith

theorem top_cell_diameter_ge {m : ℕ} (hm : 3 ≤ m) :
    (m+1)/2 ≤ diam605 (region605 (form m) (offset m) (topSigns m)) := by
  classical
  have hCell := top_cell hm
  have hBound := (Finset.mem_filter.mp hCell).2.2
  have hActive (i : Fin (m+1)) : (lineSection (form m) (offset m) (topSigns m) i).Nonempty := by
    induction i using Fin.cases
    · let p : Point := ![0,ceiling m]
      refine ⟨p,⟨(top_region_iff p).mpr ⟨le_rfl,fun j => ?_⟩,(on_line_iff 0 p).mpr (height_zero _ _).symm⟩⟩
      exact (level_below_ceiling j (by norm_num : 0 ≤ (0:ℝ)) (by positivity)).le
    · rename_i i
      let k := label i
      let p : Point := ![k,level k k]
      refine ⟨p,⟨(top_region_iff p).mpr ⟨(level_below_ceiling i (label_pos i).le (label_le i)).le,
        fun j => ?_⟩,(on_line_iff i.succ p).mpr (height_succ i k).symm⟩⟩
      change level (label j) k ≤ level k k
      rw [level_eq_square,level_eq_square k k]
      nlinarith [sq_nonneg (label j-k)]
  have hCount := active_lines_le_edges (by omega) (simple m) hBound Finset.univ (fun i _ => hActive i)
  simp only [Finset.card_univ,Fintype.card_fin] at hCount
  rw [diameter_eq_half_incidentEdges (by omega) (simple m) hCell]
  exact Nat.div_le_div_right hCount

end AttainingArrangement
