import AttainingDiameterSum

namespace AttainingArrangement

theorem achieves_bound (k : ℕ) :
    avg605 (form (k+3)) (offset (k+3)) =
      2 - 2 * (((k+5)/2 : ℕ) : ℝ) / ((((k : ℝ)+3)*((k : ℝ)+2))) := by
  classical
  let a := form (k+3)
  let b := offset (k+3)
  let D := ∑ s ∈ cells605 a b, diam605 (region605 a b s)
  let I := (cells605 a b).card
  have hEq : D + (k+5)/2 = (k+3)*(k+2) := by
    apply Nat.le_antisymm
    · exact ArrangementMeanDiameterUpper.diameter_sum_add_ceiling_le (g := k+2)
        (by omega) (simple _)
    · exact diameter_sum_add_ceiling_ge k
  have hNat : 2 * I = (k+3)*(k+2) := by
    change 2 * (cells605 a b).card = _
    rw [SweepArrangementCellCount.card_bounded_cells (g := k+2) (simple (k+3)), Nat.mul_comm 2]
    simpa using (Nat.add_one_mul_choose_eq (k+2) 1).symm
  have hI : 0 < (I : ℝ) := by
    have hp : 0 < (k+3)*(k+2) := Nat.mul_pos (by omega) (by omega)
    have hi : 0 < I := by omega
    exact_mod_cast hi
  have hReal : 2*(I : ℝ) = ((k : ℝ)+3)*((k : ℝ)+2) := by exact_mod_cast hNat
  have hSum : (D : ℝ) + (((k+5)/2 : ℕ) : ℝ) = ((k : ℝ)+3)*((k : ℝ)+2) := by
    exact_mod_cast hEq
  have hAvg : avg605 a b = (D : ℝ)/(I : ℝ) := by
    unfold avg605 D I
    simp only [Nat.cast_sum]
  change avg605 a b = _
  rw [hAvg, ← hReal]
  apply (div_eq_iff hI.ne').mpr
  have hCancel : (2 * (((k+5)/2 : ℕ) : ℝ) / (2 * (I : ℝ))) * I =
      (((k+5)/2 : ℕ) : ℝ) := by field_simp [hI.ne']
  rw [sub_mul,hCancel]
  linarith

end AttainingArrangement
