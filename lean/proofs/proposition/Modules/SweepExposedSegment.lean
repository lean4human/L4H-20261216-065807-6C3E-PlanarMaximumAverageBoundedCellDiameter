import SweepDirections

namespace SweepExposedSegment

open SweepDirections Set Filter
open scoped Topology

def lineSection {n : ℕ} (a : Forms605 2 n) (b : Fin n → ℝ)
    (s : Fin n → Bool) (i : Fin n) : Set (E605 2) :=
  {p ∈ region605 a b s | a i p = b i}

private theorem signed_eq_iff {n : ℕ} (a : Forms605 2 n) (b : Fin n → ℝ)
    (s : Fin n → Bool) (i : Fin n) (p : E605 2) :
    signedNormal a s i p = signedOffset b s i ↔ a i p = b i := by
  cases h : s i <;> simp [signedNormal, signedOffset, h]

def interpolate (p q : E605 2) (t : ℝ) : E605 2 := (1 - t) • p + t • q

theorem map_interpolate (f : E605 2 →ₗ[ℝ] ℝ) (p q : E605 2) (t : ℝ) :
    f (interpolate p q t) = (1 - t) * f p + t * f q := by
  simp [interpolate, smul_eq_mul]

/-- A section with a lower and an upper endpoint, each witnessed by
another supporting line strict at the other endpoint, is exactly the
closed segment joining those endpoints. -/
theorem lineSection_eq_segment {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    {s : Fin n → Bool} (hSimple : simple605 a b) {i j k : Fin n}
    (hij : i ≠ j) {p q : E605 2}
    (hp : p ∈ lineSection a b s i) (hq : q ∈ lineSection a b s i)
    (hpJ : signedNormal a s j p = signedOffset b s j)
    (hqJ : signedOffset b s j < signedNormal a s j q)
    (hqK : signedNormal a s k q = signedOffset b s k)
    (hpK : signedOffset b s k < signedNormal a s k p) :
    lineSection a b s i = {r | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r = interpolate p q t} := by
  ext r
  constructor
  · intro hr
    let f := signedNormal a s j
    let d := f q - f p
    let t := (f r - f p) / d
    have hd : 0 < d := by
      change 0 < signedNormal a s j q - signedNormal a s j p
      linarith
    have ht : t * d = f r - f p := div_mul_cancel₀ _ hd.ne'
    have hSameJ : f (interpolate p q t) = f r := by
      rw [map_interpolate]
      dsimp [d] at ht
      linarith [ht]
    have hSameI : a i (interpolate p q t) = a i r := by
      rw [map_interpolate, hp.2, hq.2, hr.2]
      ring
    have hRawJ : a j (interpolate p q t) = a j r := by
      dsimp [f] at hSameJ
      cases hs : s j <;> simpa [signedNormal, hs] using hSameJ
    have he : r = interpolate p q t := by
      apply sub_eq_zero.mp
      apply zero_of_two_kernels hSimple hij
      · rw [map_sub, hSameI, sub_self]
      · rw [map_sub, hRawJ, sub_self]
    have hrJ := (mem_region_iff a b s r).mp hr.1 j
    have hrK := (mem_region_iff a b s r).mp hr.1 k
    have ht0 : 0 ≤ t := by
      apply div_nonneg _ hd.le
      change 0 ≤ signedNormal a s j r - signedNormal a s j p
      linarith
    have ht1 : t ≤ 1 := by
      rw [he, map_interpolate, hqK] at hrK
      by_contra! hgt
      have hProd := mul_pos (sub_pos.mpr hgt) (sub_pos.mpr hpK)
      linarith
    exact ⟨t, ht0, ht1, he⟩
  · rintro ⟨t, ht0, ht1, rfl⟩
    constructor
    · apply (mem_region_iff a b s _).mpr
      intro i'
      rw [map_interpolate]
      have hP := (mem_region_iff a b s _).mp hp.1 i'
      have hQ := (mem_region_iff a b s _).mp hq.1 i'
      have hSum := add_le_add (mul_le_mul_of_nonneg_left hP (sub_nonneg.mpr ht1))
        (mul_le_mul_of_nonneg_left hQ ht0)
      linarith
    · rw [map_interpolate, hp.2, hq.2]
      ring

/-- The same section is an exposed edge in the frozen predicate. -/
theorem edge_of_lineSection_segment {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    {s : Fin n → Bool} {i : Fin n} {p q : E605 2}
    (hne : p ≠ q) (hp : p ∈ lineSection a b s i) (hq : q ∈ lineSection a b s i)
    (hSection : lineSection a b s i =
      {r | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r = interpolate p q t}) :
    edge605 (region605 a b s) p q := by
  let f := signedNormal a s i
  have hpEq : f p = signedOffset b s i := (signed_eq_iff a b s i p).mpr hp.2
  have hqEq : f q = signedOffset b s i := (signed_eq_iff a b s i q).mpr hq.2
  refine ⟨hne, -f, by simp [hpEq, hqEq], ?_, ?_⟩
  · intro r hr
    change -f r ≤ -f p
    rw [hpEq]
    exact neg_le_neg ((mem_region_iff a b s r).mp hr i)
  · intro r hr hEq
    have hrEq : f r = signedOffset b s i := by
      change -f r = -f p at hEq
      linarith
    have hrSection : r ∈ lineSection a b s i := ⟨hr, (signed_eq_iff a b s i r).mp hrEq⟩
    rw [hSection] at hrSection
    exact hrSection

/-- The exposed segment is bounded in the frozen coordinate predicate. -/
theorem bounded_lineSection_of_segment {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    {s : Fin n → Bool} {i : Fin n} {p q : E605 2}
    (hSection : lineSection a b s i =
      {r | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r = interpolate p q t}) :
    bounded605 (lineSection a b s i) := by
  refine ⟨‖p‖ + ‖q‖, fun r hr j => ?_⟩
  rw [hSection] at hr
  obtain ⟨t, ht0, ht1, rfl⟩ := hr
  have hNorm : ‖interpolate p q t‖ ≤ ‖p‖ + ‖q‖ := by
    unfold interpolate
    calc
      ‖(1 - t) • p + t • q‖ ≤ ‖(1 - t) • p‖ + ‖t • q‖ := norm_add_le _ _
      _ = (1 - t) * ‖p‖ + t * ‖q‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
      _ ≤ ‖p‖ + ‖q‖ := by
        have hp := mul_nonneg ht0 (norm_nonneg p)
        have hq := mul_nonneg (sub_nonneg.mpr ht1) (norm_nonneg q)
        linarith
  exact (by simpa only [Real.norm_eq_abs] using
    ((pi_norm_le_iff_of_nonempty (interpolate p q t)).mp hNorm) j)

theorem exposed_edge_has_bounded_neighbor {n : ℕ} (hn : 2 ≤ n)
    {a : Forms605 2 n} {b : Fin n → ℝ} {s : Fin n → Bool}
    (hSimple : simple605 a b) (hu : ¬ bounded605 (region605 a b s))
    {i : Fin n} {p q : E605 2} (hp : p ∈ lineSection a b s i)
    (hSection : lineSection a b s i =
      {r | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r = interpolate p q t}) :
    bounded605 (region605 a b (flipSign s i)) :=
  (bounded_section_has_bounded_side hn hSimple i ⟨p, hp.1, hp.2⟩
    (bounded_lineSection_of_segment hSection)).resolve_left hu

/-- A nontrivial bounded section determines its unbounded side
uniquely. Another sign pattern containing the same endpoints can only
flip the sign of the supporting line. -/
theorem unbounded_side_unique {n : ℕ} (hn : 2 ≤ n)
    {a : Forms605 2 n} {b : Fin n → ℝ} {s t : Fin n → Bool}
    (hSimple : simple605 a b) {i : Fin n} {p q : E605 2}
    (hNe : p ≠ q) (hp : p ∈ lineSection a b s i) (hq : q ∈ lineSection a b s i)
    (hp' : p ∈ region605 a b t) (hq' : q ∈ region605 a b t)
    (hS : ¬ bounded605 (region605 a b s)) (hT : ¬ bounded605 (region605 a b t))
    (hBound : bounded605 (lineSection a b s i)) : s = t := by
  have hOn (x : E605 2) (hxs : x ∈ region605 a b s) (hxt : x ∈ region605 a b t)
      (j : Fin n) (hSign : s j ≠ t j) : a j x = b j := by
    have hs : if s j then a j x ≤ b j else b j ≤ a j x := hxs j
    have ht : if t j then a j x ≤ b j else b j ≤ a j x := hxt j
    cases hsj : s j <;> cases htj : t j <;> simp_all <;> linarith
  have hOther (j : Fin n) (hj : j ≠ i) : s j = t j := by
    by_contra he
    have hpJ := hOn p hp.1 hp' j he
    have hqJ := hOn q hq.1 hq' j he
    apply hNe
    apply sub_eq_zero.mp (zero_of_two_kernels hSimple hj.symm _ _)
    · rw [map_sub, hp.2, hq.2, sub_self]
    · rw [map_sub, hpJ, hqJ, sub_self]
  by_cases hEq : s i = t i
  · exact funext fun j => by by_cases hj : j = i <;> aesop
  · have ht : t = flipSign s i := by
      funext j
      by_cases hj : j = i
      · subst j
        cases hsi : s i <;> cases hti : t i <;> simp_all [flipSign]
      · simpa [flipSign, Function.update_of_ne hj] using (hOther j hj).symm
    rw [ht] at hT
    exact (hT ((bounded_section_has_bounded_side hn hSimple i ⟨p,hp.1,hp.2⟩
      hBound).resolve_left hS)).elim

private theorem lineSection_flip {n : ℕ} (a : Forms605 2 n) (b : Fin n → ℝ)
    (s : Fin n → Bool) (i : Fin n) :
    lineSection a b (flipSign s i) i = lineSection a b s i := by
  have memRegion (x : E605 2) (hx : a i x = b i) :
      x ∈ region605 a b (flipSign s i) ↔ x ∈ region605 a b s := by
    change (∀ j, if flipSign s i j then a j x ≤ b j else b j ≤ a j x) ↔
      ∀ j, if s j then a j x ≤ b j else b j ≤ a j x
    apply forall_congr'
    intro j
    by_cases he : j = i
    · subst j
      simp [hx]
    · simp [flipSign, Function.update_of_ne he]
  ext x
  exact ⟨fun h => ⟨(memRegion x h.2).mp h.1, h.2⟩,
    fun h => ⟨(memRegion x h.2).mpr h.1, h.2⟩⟩

/-- The midpoint of a nontrivial section has strict signs on every
other line. Moving slightly into the opposite half-plane gives a strict
witness to that neighboring region. -/
theorem exists_strict_in_neighbor {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    {s : Fin n → Bool} (hSimple : simple605 a b) {i : Fin n} {p q : E605 2}
    (hp : p ∈ lineSection a b s i) (hq : q ∈ lineSection a b s i) (hNe : p ≠ q) :
    ∃ x : E605 2, ∀ j, if flipSign s i j then a j x < b j else b j < a j x := by
  let mid := interpolate p q (1 / 2)
  have hmLine : a i mid = b i := by
    rw [map_interpolate, hp.2, hq.2]
    ring
  have hmStrict (j : Fin n) (hj : j ≠ i) :
      signedOffset b (flipSign s i) j < signedNormal a (flipSign s i) j mid := by
    have hP := (mem_region_iff a b s p).mp hp.1 j
    have hQ := (mem_region_iff a b s q).mp hq.1 j
    have hNotBoth : ¬ (signedNormal a s j p = signedOffset b s j ∧
        signedNormal a s j q = signedOffset b s j) := by
      rintro ⟨h₁,h₂⟩
      apply hNe
      have hjP := (signed_eq_iff a b s j p).mp h₁
      have hjQ := (signed_eq_iff a b s j q).mp h₂
      apply sub_eq_zero.mp (zero_of_two_kernels hSimple hj.symm _ _)
      · rw [map_sub, hp.2, hq.2, sub_self]
      · rw [map_sub, hjP, hjQ, sub_self]
    have hOffset : signedOffset b (flipSign s i) j = signedOffset b s j := by
      simp [signedOffset, flipSign, Function.update_of_ne hj]
    rw [hOffset, signedNormal_same a s hj, map_interpolate]
    by_contra! h
    exact hNotBoth ⟨by linarith, by linarith⟩
  obtain ⟨w, hw⟩ := exists_unit_normal_value hSimple (flipSign s i) i
  let eps (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  have hEps : Tendsto eps atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_mono (fun k : ℕ => le_add_of_nonneg_right (by norm_num : 0 ≤ (1 : ℝ)))
      tendsto_natCast_atTop_atTop)
  let approach (k : ℕ) := mid + eps k • w
  have hLim : Tendsto approach atTop (𝓝 mid) := by
    simpa [approach] using tendsto_const_nhds.add (hEps.smul_const w)
  have hEventually : ∀ᶠ k : ℕ in atTop, ∀ j : {j : Fin n // j ≠ i},
      signedOffset b (flipSign s i) j.val < signedNormal a (flipSign s i) j.val (approach k) := by
    apply eventually_all.mpr
    intro j
    have hCont := (signedNormal a (flipSign s i) j.val).continuous_of_finiteDimensional
    exact (hCont.continuousAt.tendsto.comp hLim).eventually (lt_mem_nhds (hmStrict j.val j.property))
  obtain ⟨k, hk⟩ := hEventually.exists
  refine ⟨approach k, fun j => ?_⟩
  suffices hh : signedOffset b (flipSign s i) j < signedNormal a (flipSign s i) j (approach k) by
    cases hs : flipSign s i j <;> simpa [signedNormal, signedOffset, hs] using hh
  by_cases hj : j = i
  · subst j
    have hmEq := (signed_eq_iff a b (flipSign s i) i mid).mpr hmLine
    simp only [approach, map_add, map_smul, smul_eq_mul, hw, hmEq, mul_one]
    have hPos : 0 < eps k := inv_pos.mpr (by positivity)
    linarith
  · exact hk ⟨j,hj⟩

/-- A finite exposed segment of an unbounded sign region is an edge of
an actual bounded cell in the frozen Lean target. -/
theorem finite_edge_mem_neighbor_cell {n : ℕ} (hn : 2 ≤ n)
    {a : Forms605 2 n} {b : Fin n → ℝ} {s : Fin n → Bool}
    (hSimple : simple605 a b) (hu : ¬ bounded605 (region605 a b s))
    {i : Fin n} {p q : E605 2}
    (hp : p ∈ lineSection a b s i) (hq : q ∈ lineSection a b s i) (hNe : p ≠ q)
    (hSection : lineSection a b s i =
      {r | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r = interpolate p q t}) :
    flipSign s i ∈ cells605 a b ∧ edge605 (region605 a b (flipSign s i)) p q := by
  classical
  have hBound := exposed_edge_has_bounded_neighbor hn hSimple hu hp hSection
  constructor
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, exists_strict_in_neighbor hSimple hp hq hNe, hBound⟩
  · have hSame := lineSection_flip a b s i
    exact edge_of_lineSection_segment hNe (hSame.symm ▸ hp) (hSame.symm ▸ hq) (hSame.trans hSection)

private theorem both_end_values_ge {α β c v : ℝ} (hv0 : 0 < v) (hv1 : v < 1)
    (hInterior : ∀ t : ℝ, 0 < t → t < 1 → (1 - t) * α + t * β ≠ c)
    (hMiddle : c ≤ (1 - v) * α + v * β) : c ≤ α ∧ c ≤ β := by
  have hPos : c < (1 - v) * α + v * β :=
    lt_of_le_of_ne hMiddle (hInterior v hv0 hv1).symm
  constructor
  · by_contra! h
    have hβ : c < β := by
      by_contra! hβ
      have hl := mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr hv1.le)
      have hr := mul_le_mul_of_nonneg_left hβ hv0.le
      linarith
    have hd : 0 < β - α := by linarith
    let t := (c - α) / (β - α)
    have ht0 : 0 < t := div_pos (sub_pos.mpr h) hd
    have ht1 : t < 1 := (div_lt_iff₀ hd).mpr (by linarith)
    have ht : t * (β - α) = c - α := div_mul_cancel₀ _ hd.ne'
    exact hInterior t ht0 ht1 (by linarith [ht])
  · by_contra! h
    have hα : c < α := by
      by_contra! hα
      have hl := mul_le_mul_of_nonneg_left hα (sub_nonneg.mpr hv1.le)
      have hr := mul_le_mul_of_nonneg_left h.le hv0.le
      linarith
    have hd : 0 < α - β := by linarith
    let t := (α - c) / (α - β)
    have ht0 : 0 < t := div_pos (sub_pos.mpr hα) hd
    have ht1 : t < 1 := (div_lt_iff₀ hd).mpr (by linarith)
    have ht : t * (α - β) = α - c := div_mul_cancel₀ _ hd.ne'
    exact hInterior t ht0 ht1 (by linarith [ht])

theorem vertex_of_two_active_lines {n : ℕ} {a : Forms605 2 n}
    {b : Fin n → ℝ} {s : Fin n → Bool} (hSimple : simple605 a b)
    {i j : Fin n} (hij : i ≠ j) {p : E605 2}
    (hp : p ∈ region605 a b s) (hpI : a i p = b i) (hpJ : a j p = b j) :
    vertex605 (region605 a b s) p := by
  refine ⟨hp, fun y hy z hz hMid => ?_⟩
  have hActive (k : Fin n) (hk : a k p = b k) : a k y = a k z := by
    let f := signedNormal a s k
    have hpEq : f p = signedOffset b s k := (signed_eq_iff a b s k p).mpr hk
    have hyGe : signedOffset b s k ≤ f y := (mem_region_iff a b s y).mp hy k
    have hzGe : signedOffset b s k ≤ f z := (mem_region_iff a b s z).mp hz k
    have hVal := congrArg f hMid
    rw [map_add, map_add, hpEq] at hVal
    have hyEq : f y = signedOffset b s k := by linarith
    have hzEq : f z = signedOffset b s k := by linarith
    exact ((signed_eq_iff a b s k y).mp hyEq).trans ((signed_eq_iff a b s k z).mp hzEq).symm
  apply sub_eq_zero.mp (zero_of_two_kernels hSimple hij _ _)
  · rw [map_sub, hActive i hpI, sub_self]
  · rw [map_sub, hActive j hpJ, sub_self]

/-- When a region contains an interior point of a segment between consecutive
crossings, the whole section on the supporting line is that segment. -/
theorem lineSection_of_clear_segment {n : ℕ}
    {a : Forms605 2 n} {b : Fin n → ℝ} {s : Fin n → Bool}
    (hSimple : simple605 a b)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) {p q : E605 2}
    (hNe : p ≠ q) (hpI : a i p = b i) (hqI : a i q = b i)
    (hpJ : a j p = b j) (hqK : a k q = b k)
    (hNoCross : ∀ l : Fin n, l ≠ i → ∀ t : ℝ, 0 < t → t < 1 →
      a l (interpolate p q t) ≠ b l)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hMid : interpolate p q u ∈ region605 a b s) :
    lineSection a b s i = {r | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r = interpolate p q t} := by
  have hEnds (l : Fin n) : signedOffset b s l ≤ signedNormal a s l p ∧
      signedOffset b s l ≤ signedNormal a s l q := by
    by_cases hli : l = i
    · subst l
      exact ⟨((signed_eq_iff a b s i p).mpr hpI).ge, ((signed_eq_iff a b s i q).mpr hqI).ge⟩
    · refine both_end_values_ge hu0 hu1 (fun t ht0 ht1 he => ?_) ?_
      · rw [← map_interpolate] at he
        exact hNoCross l hli t ht0 ht1 ((signed_eq_iff a b s l _).mp he)
      · rw [← map_interpolate]
        exact (mem_region_iff a b s _).mp hMid l
  have hp : p ∈ lineSection a b s i :=
    ⟨(mem_region_iff a b s p).mpr (fun l => (hEnds l).1), hpI⟩
  have hq : q ∈ lineSection a b s i :=
    ⟨(mem_region_iff a b s q).mpr (fun l => (hEnds l).2), hqI⟩
  have hQJ : signedOffset b s j < signedNormal a s j q := by
    refine lt_of_le_of_ne (hEnds j).2 (fun he => ?_)
    have hjQ := (signed_eq_iff a b s j q).mp he.symm
    apply hNe
    apply sub_eq_zero.mp (zero_of_two_kernels hSimple hij _ _)
    · rw [map_sub, hpI, hqI, sub_self]
    · rw [map_sub, hpJ, hjQ, sub_self]
  have hPK : signedOffset b s k < signedNormal a s k p := by
    refine lt_of_le_of_ne (hEnds k).1 (fun he => ?_)
    have hkP := (signed_eq_iff a b s k p).mp he.symm
    apply hNe
    apply sub_eq_zero.mp (zero_of_two_kernels hSimple hik _ _)
    · rw [map_sub, hpI, hqI, sub_self]
    · rw [map_sub, hkP, hqK, sub_self]
  exact lineSection_eq_segment hSimple hij hp hq
    ((signed_eq_iff a b s j p).mpr hpJ) hQJ ((signed_eq_iff a b s k q).mpr hqK) hPK

/-- Both sides of a segment between consecutive crossings are strict
sign regions. Each exposes the segment, and at least one is bounded. -/
theorem clear_segment_has_two_sides {n : ℕ} (hn : 2 ≤ n)
    {a : Forms605 2 n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) {p q : E605 2}
    (hNe : p ≠ q) (hpI : a i p = b i) (hqI : a i q = b i)
    (hpJ : a j p = b j) (hqK : a k q = b k)
    (hNoCross : ∀ l ≠ i, ∀ t : ℝ, 0 < t → t < 1 → a l (interpolate p q t) ≠ b l) :
    ∃ s : Fin n → Bool,
      s ≠ flipSign s i ∧
      (∀ u, (u = s ∨ u = flipSign s i) →
        (∃ r : E605 2, ∀ l, if u l then a l r < b l else b l < a l r) ∧
        p ∈ region605 a b u ∧ q ∈ region605 a b u ∧
        edge605 (region605 a b u) p q ∧
        lineSection a b u i = {r | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r = interpolate p q t}) ∧
      (s ∈ cells605 a b ∨ flipSign s i ∈ cells605 a b) := by
  classical
  let mid := interpolate p q (1/2)
  let s (l : Fin n) : Bool := decide (a l mid ≤ b l)
  have hm : mid ∈ region605 a b s := by
    intro l
    by_cases h : a l mid ≤ b l
    · simp [s, h]
    · simp [s, h, (lt_of_not_ge h).le]
  have hSection := lineSection_of_clear_segment hSimple hij hik hNe hpI hqI hpJ hqK
    hNoCross (u := 1/2) (by norm_num) (by norm_num) hm
  have hp : p ∈ lineSection a b s i := by
    rw [hSection]
    exact ⟨0,le_rfl,by norm_num,by simp [interpolate]⟩
  have hq : q ∈ lineSection a b s i := by
    rw [hSection]
    exact ⟨1,by norm_num,le_rfl,by simp [interpolate]⟩
  have hSame := lineSection_flip a b s i
  have hp' : p ∈ lineSection a b (flipSign s i) i := hSame.symm ▸ hp
  have hq' : q ∈ lineSection a b (flipSign s i) i := hSame.symm ▸ hq
  have hFlip : flipSign (flipSign s i) i = s := by
    funext l
    by_cases he : l = i
    · subst l
      simp [flipSign]
    · simp [flipSign, Function.update_of_ne he]
  have hStrictS := exists_strict_in_neighbor hSimple hp' hq' hNe
  rw [hFlip] at hStrictS
  have hStrictT := exists_strict_in_neighbor hSimple hp hq hNe
  refine ⟨s, ?_, ?_, ?_⟩
  · intro he
    have h := congrFun he i
    cases hs : s i <;> simp [flipSign, hs] at h
  · rintro u (rfl | rfl)
    · exact ⟨hStrictS,hp.1,hq.1,edge_of_lineSection_segment hNe hp hq hSection,hSection⟩
    · have hSection' := hSame.trans hSection
      exact ⟨hStrictT,hp'.1,hq'.1,edge_of_lineSection_segment hNe hp' hq' hSection',hSection'⟩
  · rcases bounded_section_has_bounded_side hn hSimple i ⟨p,hp.1,hp.2⟩
      (bounded_lineSection_of_segment hSection) with hb | hb
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hStrictS,hb⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hStrictT,hb⟩)

/-- A segment between consecutive crossings on a line, with an interior point
in an unbounded region, is an exposed edge of that region and a genuine
bounded cell on the other side. Its endpoints are vertices of both. -/
theorem consecutive_crossings_give_external_edge {n : ℕ} (hn : 2 ≤ n)
    {a : Forms605 2 n} {b : Fin n → ℝ} {s : Fin n → Bool}
    (hSimple : simple605 a b) (hu : ¬ bounded605 (region605 a b s))
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) {p q : E605 2}
    (hNe : p ≠ q) (hpI : a i p = b i) (hqI : a i q = b i)
    (hpJ : a j p = b j) (hqK : a k q = b k)
    (hNoCross : ∀ l : Fin n, l ≠ i → ∀ t : ℝ, 0 < t → t < 1 →
      a l (interpolate p q t) ≠ b l)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hMid : interpolate p q u ∈ region605 a b s) :
    vertex605 (region605 a b s) p ∧ vertex605 (region605 a b s) q ∧
      edge605 (region605 a b s) p q ∧ flipSign s i ∈ cells605 a b ∧
      vertex605 (region605 a b (flipSign s i)) p ∧
      vertex605 (region605 a b (flipSign s i)) q ∧
      edge605 (region605 a b (flipSign s i)) p q ∧
      lineSection a b s i = {r | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r = interpolate p q t} := by
  have hSegment := lineSection_of_clear_segment hSimple hij hik hNe hpI hqI hpJ hqK
    hNoCross hu0 hu1 hMid
  have hp : p ∈ lineSection a b s i := by
    rw [hSegment]
    exact ⟨0, le_rfl, by norm_num, by simp [interpolate]⟩
  have hq : q ∈ lineSection a b s i := by
    rw [hSegment]
    exact ⟨1, by norm_num, le_rfl, by simp [interpolate]⟩
  obtain ⟨hCell, hEdge⟩ := finite_edge_mem_neighbor_cell hn hSimple hu hp hq hNe hSegment
  have hEq := lineSection_flip a b s i
  have hp' : p ∈ lineSection a b (flipSign s i) i := hEq.symm ▸ hp
  have hq' : q ∈ lineSection a b (flipSign s i) i := hEq.symm ▸ hq
  exact ⟨vertex_of_two_active_lines hSimple hij hp.1 hpI hpJ,
    vertex_of_two_active_lines hSimple hik hq.1 hqI hqK,
    edge_of_lineSection_segment hNe hp hq hSegment, hCell,
    vertex_of_two_active_lines hSimple hij hp'.1 hpI hpJ,
    vertex_of_two_active_lines hSimple hik hq'.1 hqI hqK, hEdge, hSegment⟩

end SweepExposedSegment
