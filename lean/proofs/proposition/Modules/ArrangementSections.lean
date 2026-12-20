import ArrangementVertices

namespace ArrangementSections

open SweepDirections SweepExposedSegment ArrangementVertices

theorem isClosed_region {n : ℕ} (a : Forms605 2 n) (b : Fin n → ℝ)
    (s : Fin n → Bool) : IsClosed (region605 a b s) := by
  have he : region605 a b s =
      ⋂ i, {p | signedOffset b s i ≤ signedNormal a s i p} := by
    ext p
    simpa using mem_region_iff a b s p
  rw [he]
  exact isClosed_iInter (fun i => isClosed_le continuous_const
    (signedNormal a s i).continuous_of_finiteDimensional)

theorem isCompact_region {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    {s : Fin n → Bool} (hb : bounded605 (region605 a b s)) :
    IsCompact (region605 a b s) := by
  obtain ⟨R,hR⟩ := hb
  apply (isCompact_closedBall (0 : E605 2) (max R 0)).of_isClosed_subset (isClosed_region a b s)
  intro p hp
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonempty]
  intro i
  exact (hR p hp i).trans (le_max_left _ _)

theorem isCompact_lineSection {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    {s : Fin n → Bool} (hb : bounded605 (region605 a b s)) (i : Fin n) :
    IsCompact (lineSection a b s i) := by
  change IsCompact (region605 a b s ∩ {p | a i p = b i})
  exact (isCompact_region hb).inter_right
    (isClosed_eq (a i).continuous_of_finiteDimensional continuous_const)

private theorem signed_eq_raw {n : ℕ}
    (a : Forms605 2 n) (b : Fin n → ℝ) (s : Fin n → Bool)
    (i : Fin n) (x : E605 2) :
    signedNormal a s i x = signedOffset b s i ↔ a i x = b i := by
  cases h : s i <;> simp [signedNormal,signedOffset,h]

theorem exists_other_point_on_section {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {s : Fin n → Bool} {i : Fin n}
    {p : E605 2} (hp : p ∈ lineSection a b s i) :
    ∃ q ∈ lineSection a b s i, q ≠ p := by
  obtain ⟨d,hd,hD⟩ := exists_nonzero_kernel_direction (a i)
  have hBuild (v : E605 2) (hv : v ≠ 0) (hIv : a i v = 0)
      (hDir : ∀ j, a j p = b j → 0 ≤ signedNormal a s j v) : ∃ q ∈ lineSection a b s i, q ≠ p := by
    obtain ⟨t,ht,hStep⟩ := exists_step_mem_region hp.1 v hDir
    refine ⟨p + t • v, ⟨hStep,?_⟩,?_⟩
    · rw [map_add,map_smul,hIv,smul_zero,add_zero]
      exact hp.2
    · intro he
      have hZero : t • v = 0 := by
        apply add_left_cancel (a := p)
        simpa using he
      exact hv ((smul_eq_zero.mp hZero).resolve_left ht.ne')
  have hI0 : signedNormal a s i d = 0 := by
    cases h : s i <;> simp [signedNormal,h,hD]
  by_cases hOther : ∃ j, i ≠ j ∧ a j p = b j
  · obtain ⟨j,hij,hj⟩ := hOther
    rcases le_total 0 (signedNormal a s j d) with h | h
    · apply hBuild d hd hD
      intro k hk
      rcases active_eq_of_two_active hSimple hij hp.2 hj hk with rfl | rfl
      · rw [hI0]
      · exact h
    · apply hBuild (-d) (neg_ne_zero.mpr hd) (by simp [hD])
      intro k hk
      rcases active_eq_of_two_active hSimple hij hp.2 hj hk with rfl | rfl
      · simp [hI0]
      · simpa using h
  · apply hBuild d hd hD
    intro k hk
    have he : i = k := by
      by_contra h
      exact hOther ⟨k,h,hk⟩
    subst k
    rw [hI0]

/-- A supporting line that meets a bounded region cuts out a nontrivial
segment whose endpoints satisfy the frozen vertex predicate. -/
theorem lineSection_has_vertex_endpoints {n : ℕ} (hn : 2 ≤ n)
    {a : Forms605 2 n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    {s : Fin n → Bool} (hb : bounded605 (region605 a b s)) {i : Fin n}
    {x : E605 2} (hx : x ∈ lineSection a b s i) :
    ∃ p q : E605 2, p ≠ q ∧ p ∈ lineSection a b s i ∧ q ∈ lineSection a b s i ∧
      vertex605 (region605 a b s) p ∧ vertex605 (region605 a b s) q ∧
      lineSection a b s i = {r | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r = interpolate p q t} := by
  classical
  obtain ⟨d,hd,hD⟩ := exists_nonzero_kernel_direction (a i)
  have hOther : ∃ j : Fin n, i ≠ j := by
    let z : Fin n := ⟨0,by omega⟩
    let o : Fin n := ⟨1,by omega⟩
    by_cases hi : i = z
    · refine ⟨o,fun he => ?_⟩
      have h := congrArg Fin.val (hi.symm.trans he)
      simp [z,o] at h
    · exact ⟨z,hi⟩
  obtain ⟨j,hij⟩ := hOther
  have hdj : a j d ≠ 0 := fun h => hd (zero_of_two_kernels hSimple hij hD h)
  let parameter (p : E605 2) := (a j p - a j x) / a j d
  have hCoord (r : E605 2) (hR : a i r = b i) : r = x + parameter r • d := by
    apply sub_eq_zero.mp
    apply zero_of_two_kernels hSimple hij
    · rw [map_sub,map_add,map_smul,hR,hx.2,hD,smul_zero,add_zero,sub_self]
    · rw [map_sub,map_add,map_smul,smul_eq_mul]
      have hMul : parameter r * a j d = a j r - a j x := div_mul_cancel₀ _ hdj
      linarith
  have hInj {p q : E605 2} (hp : a i p = b i) (hq : a i q = b i)
      (h : parameter p = parameter q) : p = q := by
    rw [hCoord p hp, hCoord q hq, h]
  have hParam (p : E605 2) (t : ℝ) :
      parameter (p + t • d) = parameter p + t := by
    dsimp [parameter]
    rw [map_add,map_smul,smul_eq_mul]
    field_simp [hdj]
    ring
  let range := parameter '' lineSection a b s i
  have hCompact : IsCompact range := (isCompact_lineSection hb i).image
    (((a j).continuous_of_finiteDimensional.sub continuous_const).div_const _)
  have hNonempty : range.Nonempty := ⟨parameter x,x,hx,rfl⟩
  obtain ⟨lo,hLo⟩ := hCompact.exists_isLeast hNonempty
  obtain ⟨hi,hHi⟩ := hCompact.exists_isGreatest hNonempty
  obtain ⟨p,hp,hpL⟩ := hLo.1
  obtain ⟨q,hq,hqR⟩ := hHi.1
  have hNe : p ≠ q := by
    intro he
    obtain ⟨y,hy,hyx⟩ := exists_other_point_on_section hSimple hx
    have hSame (r : E605 2) (hr : r ∈ lineSection a b s i) : parameter r = parameter p := by
      have hm : parameter r ∈ range := ⟨r,hr,rfl⟩
      have h1 := hLo.2 hm
      have h2 := hHi.2 hm
      rw [← hpL] at h1
      rw [← hqR, ← he] at h2
      exact h2.antisymm h1
    exact hyx (hInj hy.2 hx.2 ((hSame y hy).trans (hSame x hx).symm))
  have hVertex (r : E605 2) (hr : r ∈ lineSection a b s i)
      (hExt : IsLeast range (parameter r) ∨ IsGreatest range (parameter r)) :
      vertex605 (region605 a b s) r := by
    apply (vertex_iff_two_active hSimple).mpr
    refine ⟨hr.1,?_⟩
    by_contra hNo
    have hTang (k : Fin n) (hk : a k r = b k) : a k d = 0 := by
      by_cases he : k = i
      · simpa [he] using hD
      · exact (hNo ⟨i,k,Ne.symm he,hr.2,hk⟩).elim
    obtain ⟨t,ht,hm,hM⟩ := exists_two_steps_mem_region hr.1 d hTang
    have hOn (u : ℝ) : a i (r + u • d) = b i := by simp [map_add,map_smul, hD,hr.2]
    rcases hExt with hMin | hMax
    · have hv : parameter (r + (-t) • d) ∈ range := ⟨_,⟨hM,hOn _⟩,rfl⟩
      have h := hMin.2 hv
      rw [hParam] at h
      linarith
    · have hv : parameter (r + t • d) ∈ range := ⟨_,⟨hm,hOn _⟩,rfl⟩
      have h := hMax.2 hv
      rw [hParam] at h
      linarith
  have hpV : vertex605 (region605 a b s) p := hVertex p hp (Or.inl (hpL.symm ▸ hLo))
  have hqV : vertex605 (region605 a b s) q := hVertex q hq (Or.inr (hqR.symm ▸ hHi))
  have hFind {r : E605 2} (hr : vertex605 (region605 a b s) r) :
      ∃ k, i ≠ k ∧ a k r = b k := by
    obtain ⟨_,k,l,hkl,hK,hL⟩ := (vertex_iff_two_active hSimple).mp hr
    by_cases he : i = k
    · exact ⟨l,he.trans_ne hkl,hL⟩
    · exact ⟨k,he,hK⟩
  obtain ⟨u,hiu,hP⟩ := hFind hpV
  obtain ⟨v,hiv,hQ⟩ := hFind hqV
  have hCross {r z : E605 2} (hNe : r ≠ z) (hr : r ∈ lineSection a b s i)
      (hz : z ∈ lineSection a b s i) {k : Fin n} (hik : i ≠ k) (hR : a k r = b k) :
      signedOffset b s k < signedNormal a s k z := by
    apply lt_of_le_of_ne ((mem_region_iff a b s z).mp hz.1 k)
    intro h
    apply hNe
    have hZ := (signed_eq_raw a b s k z).mp h.symm
    apply sub_eq_zero.mp
    apply zero_of_two_kernels hSimple hik
    · rw [map_sub,hr.2,hz.2,sub_self]
    · rw [map_sub,hR,hZ,sub_self]
  refine ⟨p,q,hNe,hp,hq,hpV,hqV, lineSection_eq_segment hSimple hiu hp hq
    ((signed_eq_raw a b s u p).mpr hP) (hCross hNe hp hq hiu hP)
    ((signed_eq_raw a b s v q).mpr hQ) (hCross hNe.symm hq hp hiv hQ)⟩

end ArrangementSections
