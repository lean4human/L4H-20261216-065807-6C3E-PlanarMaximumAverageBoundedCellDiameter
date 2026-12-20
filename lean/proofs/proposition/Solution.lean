import Target

import AttainingMeanEquality

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  constructor
  · exact ArrangementMeanDiameterUpper.average_diameter_le n hn
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, n = k+4 := ⟨n-4,by omega⟩
    subst n
    refine ⟨AttainingArrangement.form (k+3),AttainingArrangement.offset (k+3),
      AttainingArrangement.simple (k+3),?_⟩
    rw [show k+4+1 = k+5 by omega]
    have he : ((((k+4 : ℕ) : ℝ)-1)*(((k+4 : ℕ) : ℝ)-2)) =
        ((k : ℝ)+3)*((k : ℝ)+2) := by push_cast; ring
    rw [he]
    exact AttainingArrangement.achieves_bound k
