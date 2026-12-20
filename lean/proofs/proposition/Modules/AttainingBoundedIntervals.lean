import AttainingIntervals

namespace AttainingArrangement

open SweepExposedSegment ArrangementActiveSides ArrangementPolygonDiameter

private theorem interval_cell_of_bounded {m : ℕ} {a b : Fin m} (hab : a ≤ b)
    (hBound : bounded605 (region605 (form m) (offset m) (intervalSigns a b))) :
    intervalSigns a b ∈ cells605 (form m) (offset m) := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, interval_has_strict hab,hBound⟩

theorem internal_interval_cell {m : ℕ} {a b : Fin m} (hab : a ≤ b)
    (ha : 0 < a.val) (hb : b.val+1 < m) :
    intervalSigns a b ∈ cells605 (form m) (offset m) := by
  let i := previousLine a ha
  let j := nextLine b hb
  have hia : i < a := previousLine_lt a ha
  have hbj : b < j := lt_nextLine b hb
  apply interval_cell_of_bounded hab
  apply bounded_of_x_bounds ((label i+label b)/2) ((label a+label j)/2) (label i)
  intro p hp
  have h := (interval_region_iff a b p).mp hp
  have hi : level (label i) (p 0) ≤ p 1 := by
    simpa [not_le_of_gt hia] using h.2 i
  have hj : level (label j) (p 0) ≤ p 1 := by
    simpa [not_le_of_gt hbj] using h.2 j
  have hA : p 1 ≤ level (label a) (p 0) := by simpa [hab] using h.2 a
  have hB : p 1 ≤ level (label b) (p 0) := by simpa [hab] using h.2 b
  exact ⟨abscissa_ge_of_level_le (label_strictMono (hia.trans_le hab)) (hi.trans hB),
    abscissa_le_of_level_le (label_strictMono (hab.trans_lt hbj)) (hj.trans hA),hi,h.1⟩

theorem internal_interval_diameter_ge_two {m : ℕ} {a b : Fin m} (hab : a < b)
    (ha : 0 < a.val) (hb : b.val+1 < m) :
    2 ≤ diam605 (region605 (form m) (offset m) (intervalSigns a b)) := by
  classical
  let i := previousLine a ha
  let j := nextLine b hb
  have hia : i < a := previousLine_lt a ha
  have hbj : b < j := lt_nextLine b hb
  have hCell := internal_interval_cell hab.le ha hb
  have hBound := (Finset.mem_filter.mp hCell).2.2
  have hLeft : meeting i b ∈ region605 (form m) (offset m) (intervalSigns a b) := by
    apply meeting_mem (hia.le.trans hab.le)
    · exact fun k hk => ⟨hia.le.trans hk.1,hk.2⟩
    · intro k hk
      change ¬ (a.val ≤ k.val ∧ k.val ≤ b.val) at hk
      change k.val ≤ a.val-1 ∨ b.val ≤ k.val
      omega
  have hRight : meeting a j ∈ region605 (form m) (offset m) (intervalSigns a b) := by
    apply meeting_mem (hab.le.trans hbj.le)
    · exact fun k hk => ⟨hk.1,hk.2.trans hbj.le⟩
    · intro k hk
      change ¬ (a.val ≤ k.val ∧ k.val ≤ b.val) at hk
      change k.val ≤ a.val ∨ b.val+1 ≤ k.val
      omega
  have hN : 2 ≤ m+1 := by have := b.isLt; omega
  let lines : Finset (Fin (m+1)) := {i.succ,a.succ,b.succ,j.succ}
  have hCard : lines.card = 4 := by
    have hib := hia.trans hab
    have hij := hib.trans hbj
    have haj := hab.trans hbj
    simp [lines,Finset.card_insert_of_notMem,ne_of_lt hia,ne_of_lt hib,ne_of_lt hij,
      ne_of_lt hab,ne_of_lt haj,ne_of_lt hbj]
  have hSides := active_lines_le_edges hN (simple m) hBound lines (fun l hl => by
    change l ∈ ({i.succ,a.succ,b.succ,j.succ} : Finset (Fin (m+1))) at hl
    simp only [Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact ⟨meeting i b,hLeft,meeting_on_left i b⟩
    · exact ⟨meeting a j,hRight,meeting_on_left a j⟩
    · exact ⟨meeting i b,hLeft,meeting_on_right i b⟩
    · exact ⟨meeting a j,hRight,meeting_on_right a j⟩)
  rw [hCard] at hSides
  rw [diameter_eq_half_incidentEdges hN (simple m) hCell]
  omega

theorem suffix_interval_cell {m : ℕ} {a b : Fin m} (hab : a ≤ b)
    (ha : 2 ≤ a.val) :
    intervalSigns a b ∈ cells605 (form m) (offset m) := by
  let i := previousLine a (by omega)
  have hia : i < a := previousLine_lt a (by omega)
  have hL : 2 ≤ label i := by
    have h : (1 : ℝ) ≤ (i.val : ℝ) := by
      exact_mod_cast (show 1 ≤ i.val from by change 1 ≤ a.val-1; omega)
    unfold label
    linarith
  apply interval_cell_of_bounded hab
  apply bounded_of_x_bounds ((label i+label b)/2) ((m : ℝ)^2+ceiling m) (label i)
  intro p hp
  have h := (interval_region_iff a b p).mp hp
  have hi : level (label i) (p 0) ≤ p 1 := by simpa [not_le_of_gt hia] using h.2 i
  have hB : p 1 ≤ level (label b) (p 0) := by simpa [hab] using h.2 b
  refine ⟨abscissa_ge_of_level_le (label_strictMono (hia.trans_le hab)) (hi.trans hB),?_,hi,h.1⟩
  by_cases hP : 0 ≤ p 0
  · have hiSq := mul_le_mul (label_le i) (label_le i) (label_pos i).le
        ((label_pos i).le.trans (label_le i))
    unfold level at hi
    nlinarith [mul_nonneg (show 0 ≤ 2*label i-4 by linarith) hP,h.1]
  · have hCeil : 0 ≤ (m : ℝ)^2+ceiling m := by unfold ceiling; positivity
    linarith

theorem suffix_interval_diameter_ge_two {m : ℕ} {a b : Fin m} (hab : a < b)
    (ha : 2 ≤ a.val) (hb : ∀ k : Fin m, k ≤ b) :
    2 ≤ diam605 (region605 (form m) (offset m) (intervalSigns a b)) := by
  classical
  let i := previousLine a (by omega)
  have hia : i < a := previousLine_lt a (by omega)
  have hCell := suffix_interval_cell hab.le ha
  have hBound := (Finset.mem_filter.mp hCell).2.2
  have hLeft : meeting i b ∈ region605 (form m) (offset m) (intervalSigns a b) := by
    apply meeting_mem (hia.le.trans hab.le)
    · exact fun k hk => ⟨hia.le.trans hk.1,hk.2⟩
    · intro k hk
      change ¬ (a.val ≤ k.val ∧ k.val ≤ b.val) at hk
      change k.val ≤ a.val-1 ∨ b.val ≤ k.val
      omega
  have hSlope : 0 < 2*label a-3 := by
    have h : (2 : ℝ) ≤ a.val := by exact_mod_cast ha
    unfold label
    linarith
  let x := (ceiling m+(label a)^2)/(2*label a-3)
  have hX : (m : ℝ) < x := by
    apply (lt_div_iff₀ hSlope).mpr
    have h := level_below_ceiling a (x := m) (by positivity) le_rfl
    unfold level at h
    linarith
  have hA : level (label a) x = ceiling m := by
    have he : x*(2*label a-3) = ceiling m+(label a)^2 := div_mul_cancel₀ _ hSlope.ne'
    unfold level
    linarith
  have hOrder : StrictMono (fun k : Fin m => level (label k) x) := by
    intro u v huv
    have hsub : 0 < (label v-label u)*(2*x-label u-label v) :=
      mul_pos (sub_pos.mpr (label_strictMono huv)) (by linarith [label_le u,label_le v])
    rw [← level_sub] at hsub
    exact sub_pos.mp hsub
  let p : Point := ![x,ceiling m]
  have hp : p ∈ region605 (form m) (offset m) (intervalSigns a b) := by
    apply (interval_region_iff a b p).mpr
    refine ⟨le_rfl,fun j => ?_⟩
    change if a ≤ j ∧ j ≤ b then ceiling m ≤ level (label j) x else level (label j) x ≤ ceiling m
    by_cases hj : a ≤ j
    · rw [ite_eq_left ⟨hj,hb j⟩,← hA]
      exact hOrder.monotone hj
    · rw [ite_eq_right (fun he => hj he.1),← hA]
      exact hOrder.monotone (le_of_lt (lt_of_not_ge hj))
  have hpA : form m a.succ p = offset m a.succ := by
    apply (on_line_iff _ _).mpr
    rw [height_succ]
    exact hA.symm
  have hpCeiling : form m 0 p = offset m 0 :=
    (on_line_iff _ _).mpr (height_zero _ _).symm
  let lines : Finset (Fin (m+1)) := {0,i.succ,a.succ,b.succ}
  have hCard : lines.card = 4 := by
    have h0 : (0 : Fin (m+1)) ∉ ({i.succ,a.succ,b.succ} : Finset (Fin (m+1))) := by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨(Fin.succ_ne_zero _).symm,(Fin.succ_ne_zero _).symm,(Fin.succ_ne_zero _).symm⟩
    change (insert 0 ({i.succ,a.succ,b.succ} : Finset (Fin (m+1)))).card = _
    rw [Finset.card_insert_of_notMem h0]
    simp [Finset.card_insert_of_notMem,ne_of_lt hia,ne_of_lt (hia.trans hab),ne_of_lt hab]
  have hN : 2 ≤ m+1 := by have := a.isLt; omega
  have hSides := active_lines_le_edges hN (simple m) hBound lines (fun l hl => by
    change l ∈ ({0,i.succ,a.succ,b.succ} : Finset (Fin (m+1))) at hl
    simp only [Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact ⟨p,hp,hpCeiling⟩
    · exact ⟨meeting i b,hLeft,meeting_on_left i b⟩
    · exact ⟨p,hp,hpA⟩
    · exact ⟨meeting i b,hLeft,meeting_on_right i b⟩)
  rw [hCard] at hSides
  rw [diameter_eq_half_incidentEdges hN (simple m) hCell]
  omega

end AttainingArrangement
