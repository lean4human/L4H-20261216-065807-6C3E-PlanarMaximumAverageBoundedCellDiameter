import AttainingCellBasics

namespace AttainingArrangement

open SweepExposedSegment ArrangementActiveSides ArrangementPolygonDiameter

noncomputable def meeting {m : ℕ} (i j : Fin m) : Point :=
  let x := (label i + label j) / 2
  ![x, level (label i) x]

theorem meeting_level_sub {m : ℕ} (i j k : Fin m) :
    level (label k) ((meeting i j) 0) - (meeting i j) 1 =
      -(label k - label i) * (label k - label j) := by
  change level (label k) ((label i+label j)/2) - level (label i) ((label i+label j)/2) = _
  rw [level_sub]
  ring

theorem meeting_mem {m : ℕ} {a b i j : Fin m} (hIJ : i ≤ j)
    (hInside : ∀ k, a ≤ k ∧ k ≤ b → i ≤ k ∧ k ≤ j)
    (hOutside : ∀ k, ¬(a ≤ k ∧ k ≤ b) → k ≤ i ∨ j ≤ k) :
    meeting i j ∈ region605 (form m) (offset m) (intervalSigns a b) := by
  apply (interval_region_iff _ _ _).mpr
  constructor
  · change level (label i) ((label i+label j)/2) ≤ ceiling m
    exact (level_below_ceiling i (by linarith [label_pos i,label_pos j])
      (by linarith [label_le i,label_le j])).le
  · intro k
    have h := meeting_level_sub i j k
    by_cases hk : a ≤ k ∧ k ≤ b
    · rw [ite_eq_left hk]
      obtain ⟨hi,hj⟩ := hInside k hk
      have hp := mul_nonneg (neg_nonneg.mpr (sub_nonpos.mpr (label_strictMono.monotone hj)))
        (sub_nonneg.mpr (label_strictMono.monotone hi))
      have hp' : 0 ≤ -(label k-label i)*(label k-label j) := by
        linear_combination hp
      linarith
    · rw [ite_eq_right hk]
      rcases hOutside k hk with hi | hj
      · have hp := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (label_strictMono.monotone hi))
          (sub_nonpos.mpr (label_strictMono.monotone (hi.trans hIJ)))
        linarith
      · have hp := mul_nonneg (sub_nonneg.mpr (label_strictMono.monotone (hIJ.trans hj)))
          (sub_nonneg.mpr (label_strictMono.monotone hj))
        linarith

theorem interval_has_strict {m : ℕ} {a b : Fin m} (hab : a ≤ b) :
    ∃ p : Point, ∀ i, if intervalSigns a b i then form m i p < offset m i
      else offset m i < form m i p := by
  let center := meeting a b
  let p : Point := ![center 0, center 1 - 1/2]
  refine ⟨p,(interval_strict_iff a b p).mpr ⟨?_,fun i => ?_⟩⟩
  · change level (label a) ((label a+label b)/2) - 1/2 < ceiling m
    have h := level_below_ceiling a (x := (label a+label b)/2)
      (by linarith [label_pos a,label_pos b])
      (by linarith [label_le a,label_le b])
    linarith
  · have h := meeting_level_sub a b i
    change (if a ≤ i ∧ i ≤ b then center 1 - 1/2 < level (label i) (center 0)
      else level (label i) (center 0) < center 1 - 1/2)
    by_cases hi : a ≤ i ∧ i ≤ b
    · rw [ite_eq_left hi]
      have hNonneg := mul_nonneg (neg_nonneg.mpr (sub_nonpos.mpr (label_strictMono.monotone hi.2)))
        (sub_nonneg.mpr (label_strictMono.monotone hi.1))
      change level (label i) (center 0) - center 1 = _ at h
      linarith
    · rw [ite_eq_right hi]
      have hOut : i < a ∨ b < i := by
        rcases le_or_gt a i with hal | hal
        · exact Or.inr (lt_of_not_ge (fun hir => hi ⟨hal,hir⟩))
        · exact Or.inl hal
      have hProd : 1 ≤ (label i-label a)*(label i-label b) := by
        rcases hOut with hI | hI
        · have h1 : 1 ≤ label a - label i := by linarith [label_add_one_le hI]
          have h2 : 1 ≤ label b - label i := by linarith [label_add_one_le (hI.trans_le hab)]
          nlinarith [mul_le_mul h1 h2 (by norm_num : (0:ℝ) ≤ 1) (by linarith : 0 ≤ label a-label i)]
        · have h1 : 1 ≤ label i - label a := by linarith [label_add_one_le (hab.trans_lt hI)]
          have h2 : 1 ≤ label i - label b := by linarith [label_add_one_le hI]
          nlinarith [mul_le_mul h1 h2 (by norm_num : (0:ℝ) ≤ 1) (by linarith : 0 ≤ label i-label a)]
      change level (label i) (center 0) - center 1 = _ at h
      linarith

def previousLine {m : ℕ} (i : Fin m) (_h : 0 < i.val) : Fin m :=
  ⟨i.val - 1, by have := i.isLt; omega⟩

def nextLine {m : ℕ} (i : Fin m) (h : i.val + 1 < m) : Fin m :=
  ⟨i.val + 1, h⟩

theorem previousLine_lt {m : ℕ} (i : Fin m) (h : 0 < i.val) : previousLine i h < i := by
  change i.val - 1 < i.val
  omega

theorem lt_nextLine {m : ℕ} (i : Fin m) (h : i.val+1 < m) : i < nextLine i h :=
  Nat.lt_succ_self _

theorem abscissa_ge_of_level_le {i j x : ℝ} (hij : i < j) (he : level i x ≤ level j x) :
    (i+j)/2 ≤ x := by
  have h := level_sub i j x
  have hNonneg : 0 ≤ (j-i)*(2*x-i-j) := h ▸ sub_nonneg.mpr he
  have := (mul_nonneg_iff_of_pos_left (sub_pos.mpr hij)).mp hNonneg
  linarith

theorem abscissa_le_of_level_le {i j x : ℝ} (hij : i < j) (he : level j x ≤ level i x) :
    x ≤ (i+j)/2 := by
  have h := level_sub i j x
  have hNonpos : (j-i)*(2*x-i-j) ≤ 0 := h ▸ sub_nonpos.mpr he
  by_contra! hX
  exact (mul_pos (sub_pos.mpr hij) (show 0 < 2*x-i-j by linarith)).not_ge hNonpos

theorem meeting_on_left {m : ℕ} (i j : Fin m) :
    form m i.succ (meeting i j) = offset m i.succ := by
  apply (on_line_iff _ _).mpr
  rw [height_succ]
  rfl

theorem meeting_on_right {m : ℕ} (i j : Fin m) :
    form m j.succ (meeting i j) = offset m j.succ := by
  apply (on_line_iff _ _).mpr
  rw [height_succ]
  exact level_cross_eq (label i) (label j)

end AttainingArrangement
