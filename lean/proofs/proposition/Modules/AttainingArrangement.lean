import ArrangementActiveSides

namespace AttainingArrangement

abbrev Point := E605 2

def label {m : ℕ} (i : Fin m) : ℝ := (i.val : ℝ) + 1

def level (k x : ℝ) : ℝ := (2*k-3)*x-k^2

def ceiling (m : ℕ) : ℝ := 4 * (m : ℝ)^2

noncomputable def slope (m : ℕ) : Fin (m+1) → ℝ :=
  Fin.cases 0 (fun i => 2*label i-3)

noncomputable def offset (m : ℕ) : Fin (m+1) → ℝ :=
  Fin.cases (ceiling m) (fun i => -(label i)^2)

noncomputable def form (m : ℕ) : Forms605 2 (m+1) :=
  fun i => LinearMap.proj 1 - slope m i • LinearMap.proj 0

noncomputable def height (m : ℕ) (i : Fin (m+1)) (x : ℝ) : ℝ :=
  slope m i * x + offset m i

@[simp] theorem height_zero (m : ℕ) (x : ℝ) : height m 0 x = ceiling m := by
  simp [height,slope,offset]

@[simp] theorem height_succ {m : ℕ} (i : Fin m) (x : ℝ) :
    height m i.succ x = level (label i) x := by
  simp [height,slope,offset,level,sub_eq_add_neg]

theorem form_apply {m : ℕ} (i : Fin (m+1)) (p : Point) :
    form m i p = p 1 - slope m i * p 0 := by
  simp [form,smul_eq_mul]

theorem on_line_iff {m : ℕ} (i : Fin (m+1)) (p : Point) :
    form m i p = offset m i ↔ p 1 = height m i (p 0) := by
  rw [form_apply,height]
  constructor <;> intro h <;> linarith

theorem region_iff_height {m : ℕ} (s : Fin (m+1) → Bool) (p : Point) :
    p ∈ region605 (form m) (offset m) s ↔
      ∀ i, if s i then p 1 ≤ height m i (p 0) else height m i (p 0) ≤ p 1 := by
  change (∀ i, if s i then form m i p ≤ offset m i else offset m i ≤ form m i p) ↔ _
  apply forall_congr'
  intro i
  cases s i <;> simp only [Bool.false_eq_true,ite_false,ite_true,form_apply,height]
  all_goals constructor <;> intro h <;> linarith

theorem strict_iff_height {m : ℕ} (s : Fin (m+1) → Bool) (p : Point) :
    (∀ i, if s i then form m i p < offset m i else offset m i < form m i p) ↔
      ∀ i, if s i then p 1 < height m i (p 0) else height m i (p 0) < p 1 := by
  apply forall_congr'
  intro i
  cases s i <;> simp only [Bool.false_eq_true,ite_false,ite_true,form_apply,height]
  all_goals constructor <;> intro h <;> linarith

theorem label_le {m : ℕ} (i : Fin m) : label i ≤ (m : ℝ) := by
  have h : i.val+1 ≤ m := i.isLt
  unfold label
  exact_mod_cast h

theorem label_pos {m : ℕ} (i : Fin m) : 0 < label i := by
  unfold label
  positivity

theorem label_strictMono {m : ℕ} : StrictMono (label : Fin m → ℝ) := by
  intro i j h
  have h' : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast (show i.val < j.val from h)
  unfold label
  linarith

theorem label_add_one_le {m : ℕ} {i j : Fin m} (h : i < j) : label i + 1 ≤ label j := by
  have h' : ((i.val : ℝ) + 1) ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
  unfold label
  linarith

theorem level_sub (i j x : ℝ) : level j x - level i x = (j-i)*(2*x-i-j) := by
  unfold level
  ring

theorem level_cross (i j : ℝ) : level i ((i+j)/2) = i*j-3*(i+j)/2 := by
  unfold level
  ring

theorem level_cross_eq (i j : ℝ) : level i ((i+j)/2) = level j ((i+j)/2) := by
  unfold level
  ring

theorem level_eq_cross_abscissa {i j x : ℝ} (hne : i ≠ j) (he : level i x = level j x) :
    x = (i+j)/2 := by
  have h := level_sub i j x
  rw [he,sub_self] at h
  have h0 := (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr hne.symm)
  linarith

theorem level_below_ceiling {m : ℕ} (i : Fin m) {x : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ m) :
    level (label i) x < ceiling m := by
  have hi := label_pos i
  have hIm := label_le i
  have hm : 0 < (m : ℝ) := hi.trans_le hIm
  unfold level ceiling
  nlinarith [mul_le_mul_of_nonneg_right hIm hx0, mul_le_mul_of_nonneg_left hxM hm.le,
    sq_nonneg (label i), sq_pos_of_pos hm]

private theorem family_slope_nonzero {m : ℕ} (i : Fin m) : 2*label i-3 ≠ 0 := by
  unfold label
  rcases eq_zero_or_pos i.val with he | hp
  · norm_num [he]
  · have h : 1 ≤ (i.val : ℝ) := by exact_mod_cast hp
    intro he
    linarith

theorem slopes_injective (m : ℕ) : Function.Injective (slope m) := by
  intro i j h
  induction i using Fin.cases <;> induction j using Fin.cases
  · rfl
  · exact (family_slope_nonzero _ (by simpa [slope] using h.symm)).elim
  · exact (family_slope_nonzero _ (by simpa [slope] using h)).elim
  · congr 1
    apply label_strictMono.injective
    simp only [slope,Fin.cases_succ] at h
    linarith

private theorem no_three_same_height {m : ℕ} {i j k : Fin (m+1)} {x : ℝ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hI : height m i x = height m j x) (hJ : height m i x = height m k x) : False := by
  have below {p q : Fin m} (h : p ≠ q) (he : level (label p) x = level (label q) x) :
      level (label p) x < ceiling m := by
    have hX := level_eq_cross_abscissa (fun h' => h (label_strictMono.injective h')) he
    exact level_below_ceiling p (by rw [hX]; linarith [label_pos p,label_pos q])
      (by rw [hX]; linarith [label_le p,label_le q])
  induction i using Fin.cases <;> induction j using Fin.cases <;> induction k using Fin.cases
  all_goals simp only [height_zero,height_succ,Fin.succ_inj,ne_eq] at *
  all_goals try contradiction
  · exact (below hjk (hI.symm.trans hJ)).ne hI.symm
  · exact (below hik hJ).ne hI
  · exact (below hij hI).ne hJ
  · have h1 := level_eq_cross_abscissa (fun h => hij (label_strictMono.injective h)) hI
    have h2 := level_eq_cross_abscissa (fun h => hik (label_strictMono.injective h)) hJ
    exact hjk (label_strictMono.injective (by linarith))

/-- The attaining family is the graph of the parabolic line sequence
together with a horizontal line above every crossing. -/
theorem simple (m : ℕ) : simple605 (form m) (offset m) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro i he
    have h := congrArg (fun L : Point →ₗ[ℝ] ℝ => L ![0,1]) he
    simp [form_apply] at h
  · intro T hT
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hT
    have hSlope : slope m j - slope m i ≠ 0 :=
      sub_ne_zero.mpr (fun h => hij ((slopes_injective m h).symm))
    let x := (offset m i - offset m j)/(slope m j - slope m i)
    let p : Point := ![x,height m i x]
    have hProduct : (slope m j - slope m i) * x = offset m i - offset m j := by
      rw [mul_comm,div_mul_cancel₀ _ hSlope]
    have hpI : form m i p = offset m i := (on_line_iff i p).mpr rfl
    have hpJ : form m j p = offset m j := (on_line_iff j p).mpr (by
      change height m i x = height m j x
      unfold height
      linarith)
    refine ⟨p,?_,?_⟩
    · intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    · intro q hq
      have hI := (on_line_iff i q).mp (hq i (by simp))
      have hJ := (on_line_iff j q).mp (hq j (by simp))
      have h0 : q 0 = x := by
        apply mul_left_cancel₀ hSlope
        rw [hProduct]
        unfold height at hI hJ
        linarith
      have h1 : q 1 = p 1 := by simpa [p,h0] using hI
      funext z
      fin_cases z
      · exact h0
      · exact h1
  · intro T hT
    obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := Finset.card_eq_three.mp hT
    rintro ⟨p,hp⟩
    have hI := (on_line_iff i p).mp (hp i (by simp))
    have hJ := (on_line_iff j p).mp (hp j (by simp))
    have hK := (on_line_iff k p).mp (hp k (by simp))
    exact no_three_same_height hij hik hjk (hI.symm.trans hJ) (hI.symm.trans hK)

end AttainingArrangement
