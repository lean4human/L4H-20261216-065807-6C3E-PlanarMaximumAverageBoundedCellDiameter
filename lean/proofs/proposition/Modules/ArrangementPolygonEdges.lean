import ArrangementVertices
import FiniteEdgeIncidence

namespace ArrangementPolygonEdges

open SweepDirections SweepExposedSegment ArrangementVertices FiniteArrangementEdges FiniteEdgeIncidence

private theorem interpolate_mem_region {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    {s : Fin n → Bool} {p q : E605 2} (hp : p ∈ region605 a b s) (hq : q ∈ region605 a b s)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : interpolate p q t ∈ region605 a b s := by
  apply (mem_region_iff a b s _).mpr
  intro i
  rw [map_interpolate]
  have hp' := (mem_region_iff a b s p).mp hp i
  have hq' := (mem_region_iff a b s q).mp hq i
  linarith [mul_le_mul_of_nonneg_left hp' (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left hq' ht]

theorem endpoints_active_of_interior_active {n : ℕ}
    {a : Forms605 2 n} {b : Fin n → ℝ} {s : Fin n → Bool} {i : Fin n}
    {p q : E605 2} (hp : p ∈ region605 a b s) (hq : q ∈ region605 a b s)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (he : a i (interpolate p q t) = b i) : a i p = b i ∧ a i q = b i := by
  let f := signedNormal a s i
  let c := signedOffset b s i
  have hEq (r : E605 2) : f r = c ↔ a i r = b i := by
    cases hi : s i <;> simp [f,c,signedNormal,signedOffset,hi]
  have hValue := (hEq _).mpr he
  change f (interpolate p q t) = c at hValue
  rw [map_interpolate] at hValue
  have hP : c ≤ f p := (mem_region_iff a b s p).mp hp i
  have hQ : c ≤ f q := (mem_region_iff a b s q).mp hq i
  constructor <;> apply (hEq _).mp <;> by_contra hNe
  · have hPos := mul_pos (sub_pos.mpr ht') (sub_pos.mpr (lt_of_le_of_ne hP (Ne.symm hNe)))
    have hNonneg := mul_nonneg ht.le (sub_nonneg.mpr hQ)
    linarith
  · have hPos := mul_pos ht (sub_pos.mpr (lt_of_le_of_ne hQ (Ne.symm hNe)))
    have hNonneg := mul_nonneg (sub_pos.mpr ht').le (sub_nonneg.mpr hP)
    linarith

theorem midpoint_active_of_edge {n : ℕ}
    {a : Forms605 2 n} {b : Fin n → ℝ} (hSimple : simple605 a b) {s : Fin n → Bool}
    {p q : E605 2} (hp : vertex605 (region605 a b s) p) (hq : q ∈ region605 a b s)
    (hEdge : edge605 (region605 a b s) p q) :
    ∃ i, a i (interpolate p q (1/2)) = b i := by
  obtain ⟨hNe,L,hL,hMax,hFace⟩ := hEdge
  let mid := interpolate p q (1/2)
  have hm := interpolate_mem_region hp.1 hq (t := 1/2) (by norm_num) (by norm_num)
  have hValue : L mid = L p := by
    dsimp [mid]
    rw [map_interpolate,hL]
    ring
  by_contra! hNone
  have hSteps (d : E605 2) : ∃ t : ℝ, 0 < t ∧ mid + t • d ∈ region605 a b s ∧
      mid + (-t) • d ∈ region605 a b s :=
    exists_two_steps_mem_region hm d (fun i hi => (hNone i hi).elim)
  have hZero (d : E605 2) : L d = 0 := by
    obtain ⟨t,ht,hp,hq⟩ := hSteps d
    have hPos := hMax _ hp
    have hNeg := hMax _ hq
    simp only [map_add,map_smul,smul_eq_mul,hValue] at hPos hNeg
    have htL : t * L d = 0 := by linarith
    exact (mul_eq_zero.mp htL).resolve_left ht.ne'
  obtain ⟨_,i,_,_,hpI,_⟩ := (vertex_iff_two_active hSimple).mp hp
  have hDifferent : a i p ≠ a i q := by
    intro he
    apply hNone i
    rw [map_interpolate,← he,hpI]
    ring
  obtain ⟨d,hd,hD⟩ := exists_nonzero_kernel_direction (a i)
  obtain ⟨t,ht,hStep,_⟩ := hSteps d
  obtain ⟨u,_,_,hFace⟩ := hFace _ hStep (by simp [hZero])
  change mid + t • d = interpolate p q u at hFace
  have hSame := congrArg (a i) hFace
  rw [map_add,map_smul,hD,smul_zero,add_zero] at hSame
  change a i (interpolate p q (1/2)) = a i (interpolate p q u) at hSame
  rw [map_interpolate,map_interpolate] at hSame
  have hProduct : (u - 1/2) * (a i p - a i q) = 0 := by linarith
  have hu : u = 1/2 := sub_eq_zero.mp ((mul_eq_zero.mp hProduct).resolve_right
    (sub_ne_zero.mpr hDifferent))
  rw [hu] at hFace
  change mid + t • d = mid at hFace
  have he : t • d = 0 := by
    apply add_left_cancel (a := mid)
    simpa using hFace
  exact hd ((smul_eq_zero.mp he).resolve_left ht.ne')

/-- The frozen edge predicate between two vertices is exactly an
incident segment in the finite-edge count. -/
theorem edge_iff_incident_crossings {n : ℕ} (hn : 2 ≤ n)
    {a : Forms605 2 n} {b : Fin n → ℝ} (hSimple : simple605 a b) {s : Fin n → Bool}
    {p q : E605 2} (hp : vertex605 (region605 a b s) p) (hq : vertex605 (region605 a b s) q) :
    edge605 (region605 a b s) p q ↔
      ∃ (i : Fin n) (T U : CrossingIndex n),
        (i,{T,U}) ∈ incidentEdges hSimple s ∧ p = crossingPoint hSimple T ∧
        q = crossingPoint hSimple U := by
  classical
  constructor
  · intro hEdge
    obtain ⟨i,hi⟩ := midpoint_active_of_edge hSimple hp hq.1 hEdge
    obtain ⟨hpI,hqI⟩ := endpoints_active_of_interior_active hp.1 hq.1
      (t := 1/2) (by norm_num) (by norm_num) hi
    have other {x : E605 2} (hx : vertex605 (region605 a b s) x) :
        ∃ j, j ≠ i ∧ a j x = b j := by
      obtain ⟨_,j,k,hjk,hJ,hK⟩ := (vertex_iff_two_active hSimple).mp hx
      by_cases he : j = i
      · exact ⟨k,fun hk => hjk (he.trans hk.symm),hK⟩
      · exact ⟨j,he,hJ⟩
    obtain ⟨j,hij,hJ⟩ := other hp
    obtain ⟨k,hik,hK⟩ := other hq
    let T : CrossingIndex n := ⟨{i,j},Finset.card_eq_two.mpr ⟨i,j,hij.symm,rfl⟩⟩
    let U : CrossingIndex n := ⟨{i,k},Finset.card_eq_two.mpr ⟨i,k,hik.symm,rfl⟩⟩
    have ep : p = crossingPoint hSimple T := by
      apply eq_crossingPoint
      intro l hl
      change l ∈ ({i,j} : Finset (Fin n)) at hl
      simp only [Finset.mem_insert,Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> assumption
    have eq : q = crossingPoint hSimple U := by
      apply eq_crossingPoint
      intro l hl
      change l ∈ ({i,k} : Finset (Fin n)) at hl
      simp only [Finset.mem_insert,Finset.mem_singleton] at hl
      rcases hl with rfl | rfl <;> assumption
    have hClear (l : Fin n) (hl : l ≠ i) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
        a l (interpolate p q t) ≠ b l := by
      intro he
      obtain ⟨hpL,hqL⟩ := endpoints_active_of_interior_active hp.1 hq.1 ht ht' he
      apply hEdge.1
      apply sub_eq_zero.mp
      apply zero_of_two_kernels hSimple hl.symm
      · rw [map_sub,hpI,hqI,sub_self]
      · rw [map_sub,hpL,hqL,sub_self]
    refine ⟨i,T,U,Finset.mem_filter.mpr ⟨?_,?_⟩,ep,eq⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,T,U,?_,rfl,by simp [T],by simp [U],?_⟩
      · intro h
        exact hEdge.1 (ep.trans (h ▸ eq.symm))
      · rwa [← ep,← eq]
    · intro V hV
      simp only [Finset.mem_insert,Finset.mem_singleton] at hV
      rcases hV with rfl | rfl
      · exact ep ▸ hp.1
      · exact eq ▸ hq.1
  · rintro ⟨i,T,U,hInc,rfl,rfl⟩
    obtain ⟨hFin,hPoints⟩ := Finset.mem_filter.mp hInc
    obtain ⟨T',U',t,_,hEnds,_,_,_,hAdj,hSide,_⟩ :=
      finite_edge_has_exactly_two_sides hn hSimple hFin
    have hWhere := (hAdj s).mp ⟨hPoints T' (by rw [hEnds]; simp), hPoints U' (by rw [hEnds]; simp)⟩
    have hEdge := (hSide s hWhere).2.1
    have hSet : ({T,U} : Finset (CrossingIndex n)) = {T',U'} := hEnds
    have hT : T = T' ∨ T = U' := by
      have hMem : T ∈ ({T,U} : Finset (CrossingIndex n)) := by simp
      simpa [hSet] using hMem
    have hU : U = T' ∨ U = U' := by
      have hMem : U ∈ ({T,U} : Finset (CrossingIndex n)) := by simp
      simpa [hSet] using hMem
    have hNe : T ≠ U := by
      intro he
      rw [he,Finset.pair_eq_singleton] at hSet
      have hCard := congrArg Finset.card hSet
      have hLen : ({T',U'} : Finset (CrossingIndex n)).card = 2 :=
        Finset.card_pair (fun h => hEdge.1 (congrArg (crossingPoint hSimple) h))
      rw [hLen,Finset.card_singleton] at hCard
      omega
    rcases hT with rfl | rfl <;> rcases hU with rfl | rfl
    · exact (hNe rfl).elim
    · exact hEdge
    · obtain ⟨hne,L,hL,hMax,hFace⟩ := hEdge
      refine ⟨hne.symm,L,hL.symm,fun r hr => hL.symm ▸ hMax r hr,fun r hr he => ?_⟩
      obtain ⟨u,hu,hu',h⟩ := hFace r hr (he.trans hL)
      refine ⟨1-u,by linarith,by linarith,?_⟩
      rw [h]
      module
    · exact (hNe rfl).elim

end ArrangementPolygonEdges
