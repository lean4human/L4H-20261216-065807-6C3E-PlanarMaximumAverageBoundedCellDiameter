import SweepLeftCount
import Mathlib.Data.Finset.Sort

namespace FiniteArrangementEdges

open SweepDirections SweepExposedSegment

/-- A finite edge is between two crossings on its supporting line,
with no other line meeting its interior. -/
def finiteOn {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (edge : Fin n × Finset (CrossingIndex n)) : Prop :=
  ∃ T U : CrossingIndex n, T ≠ U ∧ edge.2 = {T,U} ∧ edge.1 ∈ T.val ∧ edge.1 ∈ U.val ∧
    ∀ l ≠ edge.1, ∀ t : ℝ, 0 < t → t < 1 →
      a l (interpolate (crossingPoint hSimple T) (crossingPoint hSimple U) t) ≠ b l

noncomputable def finiteEdges {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) : Finset (Fin n × Finset (CrossingIndex n)) := by
  classical
  exact Finset.univ.filter (finiteOn hSimple)

private theorem eq_of_on_line_and_abscissa {n : ℕ}
    {a : Forms605 2 n} {b : Fin n → ℝ}
    (d e : E605 2) (h v : E605 2 →ₗ[ℝ] ℝ)
    (hFrame : ∀ p, p = h p • e + v p • d) {i : Fin n} (hDirec : a i d ≠ 0)
    {p q : E605 2} (hp : a i p = b i) (hq : a i q = b i) (hX : h p = h q) :
    p = q := by
  have hFormula (r : E605 2) (hr : a i r = b i) :
      h r * a i e + v r * a i d = b i := by
    calc
      _ = a i (h r • e + v r • d) := by simp [smul_eq_mul]
      _ = b i := (congrArg (a i) (hFrame r)).symm.trans hr
  have hp' := hFormula p hp
  have hq' := hFormula q hq
  have hEq : v p = v q := by
    have hMul : (v p - v q) * a i d = 0 := by rw [hX] at hp'; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_right hDirec)
  calc
    p = h p • e + v p • d := hFrame p
    _ = h q • e + v q • d := by rw [hX,hEq]
    _ = q := (hFrame q).symm

/-- On a nonvertical line, the open segment between two crossings is
clear precisely when no crossing on that line has intermediate abscissa. -/
theorem interior_clear_iff_no_crossing_between {n : ℕ}
    {a : Forms605 2 n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    (d e : E605 2) (h v : E605 2 →ₗ[ℝ] ℝ)
    (hFrame : ∀ p, p = h p • e + v p • d)
    {i : Fin n} (hDirec : a i d ≠ 0)
    {T U : CrossingIndex n} (hT : i ∈ T.val) (hU : i ∈ U.val)
    (hLt : h (crossingPoint hSimple T) < h (crossingPoint hSimple U)) :
    (∀ l ≠ i, ∀ t : ℝ, 0 < t → t < 1 →
      a l (interpolate (crossingPoint hSimple T) (crossingPoint hSimple U) t) ≠ b l) ↔
    ∀ V : CrossingIndex n, i ∈ V.val →
      ¬ (h (crossingPoint hSimple T) < h (crossingPoint hSimple V) ∧
        h (crossingPoint hSimple V) < h (crossingPoint hSimple U)) := by
  classical
  let p := crossingPoint hSimple T
  let q := crossingPoint hSimple U
  have hp : a i p = b i := crossingPoint_on_lines hSimple T i hT
  have hq : a i q = b i := crossingPoint_on_lines hSimple U i hU
  have hOn (t : ℝ) : a i (interpolate p q t) = b i := by rw [map_interpolate,hp,hq]; ring
  constructor
  · intro hClear V hV hInside
    let r := crossingPoint hSimple V
    let t := (h r - h p) / (h q - h p)
    have hDelta : 0 < h q - h p := sub_pos.mpr hLt
    have ht : 0 < t ∧ t < 1 := by
      exact ⟨div_pos (sub_pos.mpr hInside.1) hDelta, (div_lt_one hDelta).mpr (by linarith [hInside.2])⟩
    have hProduct : t * (h q - h p) = h r - h p := div_mul_cancel₀ _ hDelta.ne'
    have hX : h (interpolate p q t) = h r := by rw [map_interpolate]; linarith
    have hr : a i r = b i := crossingPoint_on_lines hSimple V i hV
    have hEq := eq_of_on_line_and_abscissa d e h v hFrame hDirec (hOn t) hr hX
    obtain ⟨j,k,hjk,hSet⟩ := Finset.card_eq_two.mp V.property
    have hIJ : i = j ∨ i = k := by simpa [hSet] using hV
    rcases hIJ with hIJ | hIK
    · apply hClear k (fun he => hjk (hIJ.symm.trans he.symm)) t ht.1 ht.2
      exact hEq.symm ▸ crossingPoint_on_lines hSimple V k (by simp [hSet])
    · apply hClear j (fun he => hjk (he.trans hIK)) t ht.1 ht.2
      exact hEq.symm ▸ crossingPoint_on_lines hSimple V j (by simp [hSet])
  · intro hNone l hli t ht0 ht1 hHit
    let V : CrossingIndex n := ⟨{i,l},Finset.card_eq_two.mpr ⟨i,l,hli.symm,rfl⟩⟩
    have hEq : interpolate p q t = crossingPoint hSimple V := by
      apply eq_crossingPoint
      intro j hj
      change j ∈ ({i,l} : Finset (Fin n)) at hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hOn t
      · exact hHit
    apply hNone V (by simp [V])
    rw [← hEq, map_interpolate]
    constructor
    · nlinarith [mul_pos ht0 (sub_pos.mpr hLt)]
    · nlinarith [mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hLt)]

private theorem card_crossings_on_line {n m : ℕ}
    (event : Fin m ≃ CrossingIndex n) (i : Fin n) :
    (Finset.univ.filter (fun t : Fin m => i ∈ (event t).val)).card = n - 1 := by
  classical
  let touching := (Finset.univ : Finset (Fin m)).filter (fun t => i ∈ (event t).val)
  let others := (Finset.univ : Finset (Fin n)).erase i
  have hNe (j : others) : i ≠ j.val :=
    (Finset.mem_erase.mp j.property).1.symm
  let pair (j : others) : CrossingIndex n :=
    ⟨{i,j.val},Finset.card_eq_two.mpr ⟨i,j.val,hNe j,rfl⟩⟩
  let f (j : others) : touching :=
    ⟨event.symm (pair j), by simp [touching,pair]⟩
  have hPair (j k : others) (he : pair j = pair k) : j = k := by
    have hMem : j.val ∈ (pair k).val := he ▸ (by simp [pair] : j.val ∈ (pair j).val)
    have hOr : j.val = i ∨ j.val = k.val := by simpa [pair] using hMem
    exact Subtype.ext (hOr.resolve_left (hNe j).symm)
  have hInj : Function.Injective f := by
    intro j k he
    exact hPair j k (event.symm.injective (congrArg Subtype.val he))
  have hSurj : Function.Surjective f := by
    intro t
    have hi : i ∈ (event t.val).val := (Finset.mem_filter.mp t.property).2
    obtain ⟨j,k,hjk,hSet⟩ := Finset.card_eq_two.mp (event t.val).property
    have hjk' : i = j ∨ i = k := by simpa [hSet] using hi
    have hBuild (l : Fin n) (hl : i ≠ l)
        (he : (event t.val).val = {i,l}) : ∃ j, f j = t := by
      let j : others := ⟨l,by simp [others,hl.symm]⟩
      refine ⟨j, Subtype.ext ?_⟩
      change event.symm (pair j) = t.val
      apply event.injective
      rw [Equiv.apply_symm_apply]
      exact Subtype.ext he.symm
    rcases hjk' with h | h
    · exact hBuild k (h.symm ▸ hjk) (hSet.trans (by rw [h]))
    · exact hBuild j (h.symm ▸ hjk.symm) (hSet.trans (by rw [h, Finset.pair_comm]))
  have h := Fintype.card_congr (Equiv.ofBijective f ⟨hInj,hSurj⟩)
  rw [Fintype.card_coe, Fintype.card_coe] at h
  change touching.card = n - 1
  rw [← h]
  change ((Finset.univ : Finset (Fin n)).erase i).card = n - 1
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

private theorem interpolate_reverse (p q : E605 2) (t : ℝ) :
    interpolate q p t = interpolate p q (1 - t) := by
  unfold interpolate
  module

/-- A simple arrangement contains n(n−2) finite edges. The bijection
uses the n−2 adjacent pairs in the ordered crossings along each line. -/
theorem card_finite_edges {g : ℕ} {a : Forms605 2 (g + 2)} {b : Fin (g + 2) → ℝ}
    (hSimple : simple605 a b) : (finiteEdges hSimple).card = (g + 2) * g := by
  classical
  obtain ⟨s,hs⟩ := SweepLeftCount.exists_unbounded_region a b
  obtain ⟨d,e,h,v,m,event,sample,_,_,_,hDir,_,_,hFrame,_,_,_,_,_,_,
    hSample,_⟩ := ArrangementSweepTrace.exists_trace hSimple hs
  let time (t : Fin m) := h (crossingPoint hSimple (event t))
  have hTime : StrictMono time := by
    intro t u hlt
    have hBefore : time t < sample u.castSucc := (hSample u.castSucc t).1 hlt
    have hAfter : sample u.castSucc < time u := (hSample u.castSucc u).2 le_rfl
    exact hBefore.trans hAfter
  let touching (i : Fin (g + 2)) := (Finset.univ : Finset (Fin m)).filter (fun t => i ∈ (event t).val)
  let enumerate (i : Fin (g + 2)) : Fin (g + 1) ≃o touching i :=
    (touching i).orderIsoOfFin (by simpa [touching] using card_crossings_on_line event i)
  let cross (i : Fin (g + 2)) (j : Fin (g + 1)) := event (enumerate i j).val
  let x (i : Fin (g + 2)) (j : Fin (g + 1)) := h (crossingPoint hSimple (cross i j))
  have hStrict (i : Fin (g + 2)) : StrictMono (x i) := by
    intro j k hjk
    exact hTime ((enumerate i).strictMono hjk)
  have hOn (i : Fin (g + 2)) (j : Fin (g + 1)) : i ∈ (cross i j).val :=
    (Finset.mem_filter.mp (enumerate i j).property).2
  have hIndex (i : Fin (g + 2)) (T : CrossingIndex (g + 2)) (hT : i ∈ T.val) :
      ∃ j, cross i j = T := by
    let t : touching i := ⟨event.symm T, by simp [touching,hT]⟩
    refine ⟨(enumerate i).symm t, ?_⟩
    simp [cross,t]
  let edge (i : Fin (g + 2)) (j : Fin g) : Fin (g + 2) × Finset (CrossingIndex (g + 2)) :=
    (i, {cross i j.castSucc, cross i j.succ})
  have hFinite (i : Fin (g + 2)) (j : Fin g) : edge i j ∈ finiteEdges hSimple := by
    apply Finset.mem_filter.mpr
    have hLt : x i j.castSucc < x i j.succ := hStrict i (Nat.lt_succ_self _)
    have hNe : cross i j.castSucc ≠ cross i j.succ :=
      fun he => hLt.ne (congrArg (fun T => h (crossingPoint hSimple T)) he)
    refine ⟨Finset.mem_univ _,cross i j.castSucc,cross i j.succ,hNe,rfl,hOn i _,hOn i _,?_⟩
    apply (interior_clear_iff_no_crossing_between hSimple d e h v hFrame (hDir i)
      (hOn i j.castSucc) (hOn i j.succ) hLt).mpr
    intro V hV
    obtain ⟨k,rfl⟩ := hIndex i V hV
    intro hBetween
    have hL := (hStrict i).lt_iff_lt.mp hBetween.1
    have hR := (hStrict i).lt_iff_lt.mp hBetween.2
    change j.val < k.val at hL
    change k.val < j.val + 1 at hR
    omega
  let indexed (ij : Fin (g + 2) × Fin g) : finiteEdges hSimple := ⟨edge ij.1 ij.2,hFinite ij.1 ij.2⟩
  have hInject : Function.Injective indexed := by
    rintro ⟨i,j⟩ ⟨k,l⟩ hEq
    have hPair := congrArg Subtype.val hEq
    have hLine : i = k := congrArg Prod.fst hPair
    subst k
    have hEnds : ({cross i j.castSucc, cross i j.succ} : Finset _) =
        {cross i l.castSucc, cross i l.succ} := congrArg Prod.snd hPair
    have hJ : cross i j.castSucc ∈ ({cross i l.castSucc, cross i l.succ} : Finset _) :=
      hEnds ▸ Finset.mem_insert_self _ _
    have hL : cross i l.castSucc ∈ ({cross i j.castSucc, cross i j.succ} : Finset _) :=
      hEnds.symm ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hJ hL
    have hCrossInj : Function.Injective (cross i) := fun p q heq =>
      (hStrict i).injective (congrArg (fun T => h (crossingPoint hSimple T)) heq)
    congr 1
    apply Fin.ext
    rcases hJ with hJ | hJ
    · exact congrArg (Fin.val : Fin (g + 1) → ℕ) (hCrossInj hJ)
    rcases hL with hL | hL
    · exact congrArg (Fin.val : Fin (g + 1) → ℕ) (hCrossInj hL.symm)
    · have hJ' : j.val = l.val + 1 := congrArg Fin.val (hCrossInj hJ)
      have hL' : l.val = j.val + 1 := congrArg Fin.val (hCrossInj hL)
      omega
  have hSurj : Function.Surjective indexed := by
    intro E
    obtain ⟨T,U,hNe,hEnds,hT,hU,hClear⟩ := (Finset.mem_filter.mp E.property).2
    let i := E.val.1
    obtain ⟨j,rfl⟩ := hIndex i T hT
    obtain ⟨k,rfl⟩ := hIndex i U hU
    have hAdj {p q : Fin (g + 1)} (hLt : p < q)
        (hClear : ∀ l ≠ i, ∀ t : ℝ, 0 < t → t < 1 →
          a l (interpolate (crossingPoint hSimple (cross i p))
            (crossingPoint hSimple (cross i q)) t) ≠ b l)
        (hPair : E.val.2 = {cross i p,cross i q}) : ∃ ij, indexed ij = E := by
      have hVal : p.val < q.val := hLt
      let u : Fin (g + 1) := ⟨p.val + 1, by have := q.isLt; omega⟩
      have hNext : u = q := by
        apply Fin.ext
        change p.val + 1 = q.val
        by_contra hNot
        have hLt' : u < q := show p.val + 1 < q.val by omega
        have hBetween := (interior_clear_iff_no_crossing_between hSimple d e h v hFrame (hDir i)
          (hOn i p) (hOn i q) (hStrict i hLt)).mp hClear _ (hOn i u)
        exact hBetween ⟨hStrict i (Nat.lt_succ_self _), hStrict i hLt'⟩
      let r : Fin g := ⟨p.val, by have := q.isLt; omega⟩
      have hp : r.castSucc = p := Fin.ext rfl
      have hq : r.succ = q := (Fin.ext rfl : r.succ = u).trans hNext
      refine ⟨(i,r), Subtype.ext (Prod.ext rfl ?_)⟩
      change {cross i r.castSucc,cross i r.succ} = E.val.2
      rw [hp,hq,hPair]
    have hNe' : j ≠ k := fun he => hNe (congrArg (cross i) he)
    rcases lt_or_gt_of_ne hNe' with hLt | hGt
    · exact hAdj hLt hClear hEnds
    · apply hAdj hGt _ (hEnds.trans (Finset.pair_comm _ _))
      intro l hl t ht0 ht1
      rw [interpolate_reverse]
      exact hClear l hl (1-t) (by linarith) (by linarith)
  have hCard := Fintype.card_congr (Equiv.ofBijective indexed ⟨hInject,hSurj⟩)
  simpa [Fintype.card_prod] using hCard.symm

theorem externalEdges_subset_finiteEdges {n : ℕ}
    {a : Forms605 2 n} {b : Fin n → ℝ} (hSimple : simple605 a b) :
    SweepLeftCount.externalEdges hSimple ⊆ finiteEdges hSimple := by
  classical
  intro edge hEdge
  obtain ⟨s,_,T,U,hNe,hEnds,hT,hU,_,hPQ,_,hSection⟩ := (Finset.mem_filter.mp hEdge).2
  let p := crossingPoint hSimple T
  let q := crossingPoint hSimple U
  have hp : p ∈ lineSection a b s edge.1 := by
    rw [hSection]
    exact ⟨0,le_rfl,by norm_num,by simp [interpolate,p]⟩
  have hq : q ∈ lineSection a b s edge.1 := by
    rw [hSection]
    exact ⟨1,by norm_num,le_rfl,by simp [interpolate,q]⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,T,U,hNe,hEnds,hT,hU,fun l hl t ht0 ht1 hLine => ?_⟩
  let f := signedNormal a s l
  let c := signedOffset b s l
  have hEq (u : E605 2) : f u = c ↔ a l u = b l := by
    cases he : s l <;> simp [f,c,he,signedNormal,signedOffset]
  have hHit := (hEq _).mpr hLine
  change f (interpolate p q t) = c at hHit
  rw [map_interpolate] at hHit
  have hP : c ≤ f p := (mem_region_iff a b s p).mp hp.1 l
  have hQ : c ≤ f q := (mem_region_iff a b s q).mp hq.1 l
  have hfP : f p = c := by
    by_contra h
    have hA := mul_pos (sub_pos.mpr ht1) (sub_pos.mpr (lt_of_le_of_ne hP (Ne.symm h)))
    have hB := mul_nonneg ht0.le (sub_nonneg.mpr hQ)
    linarith
  have hfQ : f q = c := by
    by_contra h
    have hA := mul_nonneg (sub_nonneg.mpr ht1.le) (sub_nonneg.mpr hP)
    have hB := mul_pos ht0 (sub_pos.mpr (lt_of_le_of_ne hQ (Ne.symm h)))
    linarith
  apply hPQ.1
  have hZero : p - q = 0 := by
    apply zero_of_two_kernels hSimple hl.symm
    · rw [map_sub,hp.2,hq.2,sub_self]
    · rw [map_sub,(hEq p).mp hfP,(hEq q).mp hfQ,sub_self]
  exact sub_eq_zero.mp hZero

/-- Any region closures containing the same finite segment agree on
every sign except possibly that of the supporting line. -/
theorem region_signs_eq_or_flip_of_clear_segment {n : ℕ}
    {a : Forms605 2 n} {b : Fin n → ℝ}
    {i : Fin n} {p q : E605 2} {s t : Fin n → Bool}
    (hpS : p ∈ region605 a b s) (hqS : q ∈ region605 a b s)
    (hpT : p ∈ region605 a b t) (hqT : q ∈ region605 a b t)
    (hClear : ∀ l ≠ i, a l (interpolate p q (1/2)) ≠ b l) :
    t = s ∨ t = flipSign s i := by
  let mid := interpolate p q (1/2)
  have hMid (u : Fin n → Bool) (hp : p ∈ region605 a b u) (hq : q ∈ region605 a b u) :
      mid ∈ region605 a b u := by
    apply (mem_region_iff a b u mid).mpr
    intro l
    change signedOffset b u l ≤ signedNormal a u l (interpolate p q (1/2))
    rw [map_interpolate]
    linarith [(mem_region_iff a b u p).mp hp l, (mem_region_iff a b u q).mp hq l]
  have hS := hMid s hpS hqS
  have hT := hMid t hpT hqT
  have hEqOff (l : Fin n) (hl : l ≠ i) : t l = s l := by
    have hs : if s l then a l mid ≤ b l else b l ≤ a l mid := hS l
    have ht : if t l then a l mid ≤ b l else b l ≤ a l mid := hT l
    cases hs' : s l <;> cases ht' : t l <;> simp [hs',ht'] at hs ht ⊢
    · exact ((hClear l hl) (le_antisymm ht hs)).elim
    · exact ((hClear l hl) (le_antisymm hs ht)).elim
  by_cases hi : t i = s i
  · left
    funext l
    by_cases hl : l = i
    · simpa [hl] using hi
    · exact hEqOff l hl
  · right
    funext l
    by_cases hl : l = i
    · subst l
      cases ht : t i <;> cases hs : s i <;> simp_all [flipSign, Function.update_self]
    · simpa [flipSign, Function.update_of_ne hl] using hEqOff l hl

/-- Each finite edge lies in exactly two region closures. Both expose it
as an edge of a region with a strict witness, and at least one is bounded. -/
theorem finite_edge_has_exactly_two_sides {n : ℕ} (hn : 2 ≤ n)
    {a : Forms605 2 n} {b : Fin n → ℝ} (hSimple : simple605 a b)
    {edge : Fin n × Finset (CrossingIndex n)} (hFinite : edge ∈ finiteEdges hSimple) :
    ∃ (T U : CrossingIndex n) (s : Fin n → Bool),
      T ≠ U ∧ edge.2 = {T,U} ∧ edge.1 ∈ T.val ∧ edge.1 ∈ U.val ∧
      s ≠ flipSign s edge.1 ∧
      (∀ t, crossingPoint hSimple T ∈ region605 a b t ∧
        crossingPoint hSimple U ∈ region605 a b t ↔ t = s ∨ t = flipSign s edge.1) ∧
      (∀ t, (t = s ∨ t = flipSign s edge.1) →
        (∃ p : E605 2, ∀ l, if t l then a l p < b l else b l < a l p) ∧
        edge605 (region605 a b t) (crossingPoint hSimple T) (crossingPoint hSimple U) ∧
        lineSection a b t edge.1 = {r | ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧
          r = interpolate (crossingPoint hSimple T) (crossingPoint hSimple U) u}) ∧
      (s ∈ cells605 a b ∨ flipSign s edge.1 ∈ cells605 a b) := by
  classical
  obtain ⟨T,U,hNe,hEnds,hT,hU,hClear⟩ := (Finset.mem_filter.mp hFinite).2
  let i := edge.1
  have hPair {V : CrossingIndex n} (hV : i ∈ V.val) :
      ∃ j, i ≠ j ∧ j ∈ V.val := by
    obtain ⟨j,k,hjk,he⟩ := Finset.card_eq_two.mp V.property
    have hi : i = j ∨ i = k := by simpa [he] using hV
    rcases hi with hi | hi
    · exact ⟨k,hi.trans_ne hjk,by simp [he]⟩
    · exact ⟨j,hi.trans_ne hjk.symm,by simp [he]⟩
  obtain ⟨j,hij,hj⟩ := hPair hT
  obtain ⟨k,hik,hk⟩ := hPair hU
  obtain ⟨u,hu⟩ := SweepLeftCount.exists_unbounded_region a b
  obtain ⟨_,horizontal,_,_,_,hSeparate⟩ :=
    exists_projection_separating_crossings (by omega) hSimple hu
  have hPointNe : crossingPoint hSimple T ≠ crossingPoint hSimple U :=
    fun h => hNe (hSeparate (congrArg horizontal h))
  obtain ⟨s,hs,hSides,hBound⟩ := clear_segment_has_two_sides hn hSimple hij hik hPointNe
    (crossingPoint_on_lines hSimple T i hT) (crossingPoint_on_lines hSimple U i hU)
    (crossingPoint_on_lines hSimple T j hj) (crossingPoint_on_lines hSimple U k hk) hClear
  obtain ⟨_,hp,hq,_,_⟩ := hSides s (Or.inl rfl)
  refine ⟨T,U,s,hNe,hEnds,hT,hU,hs,fun t => ?_,fun t ht => ?_,hBound⟩
  · constructor
    · intro ht
      exact region_signs_eq_or_flip_of_clear_segment hp hq ht.1 ht.2
        (fun l hl => hClear l hl (1/2) (by norm_num) (by norm_num))
    · intro ht
      have h := hSides t ht
      exact ⟨h.2.1,h.2.2.1⟩
  · obtain ⟨hStrict,_,_,hEdge,hSection⟩ := hSides t ht
    exact ⟨hStrict,hEdge,hSection⟩

end FiniteArrangementEdges
