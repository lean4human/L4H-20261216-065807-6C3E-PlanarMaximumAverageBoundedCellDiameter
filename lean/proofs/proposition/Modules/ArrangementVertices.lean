import SweepExposedSegment

namespace ArrangementVertices

open SweepDirections SweepExposedSegment Filter
open scoped Topology

/-- Small steps along a direction tangent to every active line stay
within the region. -/
theorem small_steps_mem_region {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    {s : Fin n → Bool} {p : E605 2} (hp : p ∈ region605 a b s)
    (d : E605 2) (hTang : ∀ i, a i p = b i → a i d = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, p + t • d ∈ region605 a b s := by
  have hWeak := (mem_region_iff a b s p).mp hp
  simp_rw [mem_region_iff]
  apply eventually_all.mpr
  intro i
  let f := signedNormal a s i
  let c := signedOffset b s i
  by_cases he : a i p = b i
  · have hZero : f d = 0 := by cases hs : s i <;> simp [f,signedNormal,hs,hTang i he]
    apply Eventually.of_forall
    intro t
    change c ≤ f (p + t • d)
    simpa [map_add,map_smul,hZero] using hWeak i
  · have hn : f p ≠ c := by
      cases hs : s i <;> simpa [f,c,signedNormal,signedOffset,hs] using he
    have hStrict : c < f p := lt_of_le_of_ne (hWeak i) hn.symm
    have hCont : Continuous (fun t : ℝ => f p + t * f d) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hAt : c < f p + (0 : ℝ) * f d := by simpa using hStrict
    filter_upwards [hCont.continuousAt.eventually (lt_mem_nhds hAt)] with t ht
    change c ≤ f (p + t • d)
    simpa [map_add,map_smul,smul_eq_mul] using ht.le

theorem exists_nonzero_kernel_direction (f : E605 2 →ₗ[ℝ] ℝ) :
    ∃ d : E605 2, d ≠ 0 ∧ f d = 0 := by
  let e₀ : E605 2 := Pi.single 0 1
  let e₁ : E605 2 := Pi.single 1 1
  by_cases h : f e₀ = 0
  · exact ⟨e₀,fun he => by simpa [e₀] using congrFun he 0,h⟩
  let d := f e₀ • e₁ - f e₁ • e₀
  refine ⟨d,fun he => h ?_,?_⟩
  · simpa [d,e₀,e₁,Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)] using congrFun he 1
  · simp [d,smul_eq_mul,mul_comm]

theorem exists_two_steps_mem_region {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    {s : Fin n → Bool} {p : E605 2} (hp : p ∈ region605 a b s)
    (d : E605 2) (hTang : ∀ i, a i p = b i → a i d = 0) :
    ∃ t : ℝ, 0 < t ∧ p + t • d ∈ region605 a b s ∧ p + (-t) • d ∈ region605 a b s := by
  have hSmall := small_steps_mem_region hp d hTang
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hSmall
  let t := ε / 2
  refine ⟨t,by positivity, hBall ?_, hBall ?_⟩
  all_goals
    simp [Metric.mem_ball, abs_of_nonneg hε.le,t]
    linarith

/-- A direction that respects the active inequalities gives a positive
step that stays in the region. -/
theorem exists_step_mem_region {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    {s : Fin n → Bool} {p : E605 2} (hp : p ∈ region605 a b s)
    (d : E605 2)
    (hDir : ∀ i, a i p = b i → 0 ≤ signedNormal a s i d) :
    ∃ t : ℝ, 0 < t ∧ p + t • d ∈ region605 a b s := by
  have hWeak := (mem_region_iff a b s p).mp hp
  have hEvent : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 ≤ t →
      signedOffset b s i ≤ signedNormal a s i (p + t • d) := by
    apply eventually_all.mpr
    intro i
    let f := signedNormal a s i
    let c := signedOffset b s i
    by_cases he : a i p = b i
    · apply Eventually.of_forall
      intro t ht
      change c ≤ f (p + t • d)
      rw [map_add,map_smul,smul_eq_mul]
      exact (hWeak i).trans (le_add_of_nonneg_right (mul_nonneg ht (hDir i he)))
    · have hn : f p ≠ c := by
        cases hs : s i <;> simpa [f,c,signedNormal,signedOffset,hs] using he
      have hStrict : c < f p := lt_of_le_of_ne (hWeak i) hn.symm
      have hCont : Continuous (fun t : ℝ => f p + t * f d) :=
        continuous_const.add (continuous_id.mul continuous_const)
      have hAt : c < f p + (0 : ℝ) * f d := by simpa using hStrict
      filter_upwards [hCont.continuousAt.eventually (lt_mem_nhds hAt)] with t ht _
      change c ≤ f (p + t • d)
      simpa [map_add,map_smul,smul_eq_mul] using ht.le
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hEvent
  let t := ε / 2
  have ht : 0 < t := by positivity
  have htB : t ∈ Metric.ball 0 ε := by
    simp [Metric.mem_ball,abs_of_nonneg hε.le,t]
    linarith
  exact ⟨t,ht,(mem_region_iff a b s _).mpr (fun i => hBall htB i ht.le)⟩

/-- Simplicity excludes a third active line at an intersection. -/
theorem active_eq_of_two_active {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {p : E605 2} {i j k : Fin n}
    (hij : i ≠ j) (hi : a i p = b i) (hj : a j p = b j) (hk : a k p = b k) :
    k = i ∨ k = j := by
  classical
  by_contra! h
  have hCard : ({i,j,k} : Finset (Fin n)).card = 3 :=
    Finset.card_eq_three.mpr ⟨i,j,k,hij,h.1.symm,h.2.symm,rfl⟩
  apply hSimple.2.2 {i,j,k} hCard
  refine ⟨p,fun l hl => ?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl <;> assumption

/-- The midpoint definition of a vertex agrees with intersection of two
active lines for all regions of the frozen simple arrangement. -/
theorem vertex_iff_two_active {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {s : Fin n → Bool} {p : E605 2} :
    vertex605 (region605 a b s) p ↔
      p ∈ region605 a b s ∧ ∃ i j : Fin n, i ≠ j ∧ a i p = b i ∧ a j p = b j := by
  constructor
  · intro hVert
    refine ⟨hVert.1,?_⟩
    by_contra hNot
    have hDirection : ∃ d : E605 2, d ≠ 0 ∧ ∀ i, a i p = b i → a i d = 0 := by
      by_cases hActive : ∃ i, a i p = b i
      · obtain ⟨i,hi⟩ := hActive
        obtain ⟨d,hd,hZero⟩ := exists_nonzero_kernel_direction (a i)
        refine ⟨d,hd,fun j hj => ?_⟩
        have hEq : i = j := by
          by_contra he
          exact hNot ⟨i,j,he,hi,hj⟩
        simpa [← hEq] using hZero
      · refine ⟨Pi.single 0 1,fun he => ?_,fun i hi => (hActive ⟨i,hi⟩).elim⟩
        have h := congrFun he 0
        simp at h
    obtain ⟨d,hd,hTang⟩ := hDirection
    obtain ⟨t,ht,hp,hq⟩ := exists_two_steps_mem_region hVert.1 d hTang
    have he : p + t • d = p + (-t) • d := hVert.2 _ hp _ hq (by module)
    apply hd
    funext j
    have h := congrFun he j
    change p j + t * d j = p j + (-t) * d j at h
    have hMul : t * d j = 0 := by linear_combination h / 2
    exact (mul_eq_zero.mp hMul).resolve_left ht.ne'
  · rintro ⟨hp,i,j,hij,hi,hj⟩
    exact vertex_of_two_active_lines hSimple hij hp hi hj

end ArrangementVertices
