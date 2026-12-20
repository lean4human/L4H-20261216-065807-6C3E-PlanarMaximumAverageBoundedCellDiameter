import TriangleArrangement

namespace TriangleCrossingForms

open SweepDirections SweepExposedSegment

private theorem crossing_only_on_pair {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {i j l : Fin n} (hij : i ≠ j)
    {p : E605 2} (hi : a i p = b i) (hj : a j p = b j) (hl : a l p = b l) :
    l = i ∨ l = j := by
  by_contra! h
  let T := triple hij h.1.symm h.2.symm
  apply hSimple.2.2 T.val (by simpa using T.property)
  refine ⟨p, fun k hk => ?_⟩
  change k ∈ ({i, j, l} : Finset (Fin n)) at hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl <;> assumption

private theorem same_sign_of_side_clear {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    {l : Fin n} {p q : E605 2} (hp : a l p ≠ b l) (hq : a l q ≠ b l)
    (hClear : ∀ t : ℝ, 0 < t → t < 1 → a l (interpolate p q t) ≠ b l) :
    (a l p < b l ∧ a l q < b l) ∨ (b l < a l p ∧ b l < a l q) := by
  have hBetween (h : a l p < b l ∧ b l < a l q ∨ a l q < b l ∧ b l < a l p) : False := by
    let t := (b l - a l p) / (a l q - a l p)
    have hNe : a l q - a l p ≠ 0 := by rcases h with h | h <;> linarith
    have hEq : t * (a l q - a l p) = b l - a l p := div_mul_cancel₀ _ hNe
    have ht : 0 < t ∧ t < 1 := by
      rcases h with h | h
      · have hPos : 0 < a l q - a l p := by linarith
        exact ⟨div_pos (by linarith) hPos, (div_lt_one hPos).mpr (by linarith)⟩
      · have hNeg : a l q - a l p < 0 := by linarith
        exact ⟨div_pos_of_neg_of_neg (by linarith) hNeg, (div_lt_one_of_neg hNeg).mpr (by linarith)⟩
    apply hClear t ht.1 ht.2
    rw [map_interpolate]
    linarith [hEq]
  rcases lt_or_gt_of_ne hp with hP | hP <;> rcases lt_or_gt_of_ne hq with hQ | hQ
  · exact Or.inl ⟨hP, hQ⟩
  · exact (hBetween (Or.inl ⟨hP, hQ⟩)).elim
  · exact (hBetween (Or.inr ⟨hQ, hP⟩)).elim
  · exact Or.inr ⟨hP, hQ⟩

private theorem vertex_cannot_mix {P : Set (E605 2)} {x p q r : E605 2}
    (hx : vertex605 P x) (hpq : p ≠ q)
    (hMem : ∀ u v w : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ w → u + v + w = 1 →
      u • p + v • q + w • r ∈ P)
    {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 ≤ w) (hSum : u + v + w = 1)
    (hX : x = u • p + v • q + w • r) : False := by
  let t := min u v
  have ht : 0 < t := lt_min hu hv
  have htU : t ≤ u := min_le_left _ _
  have htV : t ≤ v := min_le_right _ _
  let y := (u + t) • p + (v - t) • q + w • r
  let z := (u - t) • p + (v + t) • q + w • r
  have hy : y ∈ P := hMem _ _ _ (by linarith) (by linarith) hw (by linarith)
  have hz : z ∈ P := hMem _ _ _ (by linarith) (by linarith) hw (by linarith)
  have hMid : x + x = y + z := by rw [hX]; dsimp [y,z]; module
  apply hpq
  funext j
  have hEval := congrFun (hx.2 y hy z hz hMid) j
  change (u+t)*p j + (v-t)*q j + w*r j = (u-t)*p j + (v+t)*q j + w*r j at hEval
  refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left ht.ne')
  linear_combination hEval / 2

private theorem vertex_only_on_corners {P : Set (E605 2)} {x p q r : E605 2}
    (hx : vertex605 P x) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hBarycentric : ∀ x, x ∈ P ↔
      ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧ x = u • p + v • q + w • r) :
    x = p ∨ x = q ∨ x = r := by
  obtain ⟨u,v,w,hu,hv,hw,hSum,hx'⟩ := (hBarycentric x).mp hx.1
  have hMem (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hSum : u + v + w = 1) :
      u • p + v • q + w • r ∈ P := (hBarycentric _).mpr ⟨u,v,w,hu,hv,hw,hSum,rfl⟩
  rcases hu.eq_or_lt with hu | hu
  · have hu0 : u = 0 := hu.symm
    rcases hv.eq_or_lt with hv | hv
    · right; right
      have hw1 : w = 1 := by linarith
      simpa [hu0, hv.symm, hw1] using hx'
    · right; left
      have hw0 : w = 0 := by
        by_contra h
        exact vertex_cannot_mix hx hqr
          (fun a b c ha hb hc hs => by
            simpa only [add_comm, add_left_comm, add_assoc] using hMem c a b hc ha hb (by linarith))
          hv (lt_of_le_of_ne hw (Ne.symm h)) hu0.symm.le (by linarith)
          (by simpa only [add_comm, add_left_comm, add_assoc] using hx')
      have hv1 : v = 1 := by linarith
      simpa [hu0, hv1, hw0] using hx'
  · left
    have hv0 : v = 0 := by
      by_contra h
      exact vertex_cannot_mix hx hpq hMem hu (lt_of_le_of_ne hv (Ne.symm h)) hw hSum hx'
    have hw0 : w = 0 := by
      by_contra h
      exact vertex_cannot_mix hx hpr
        (fun a b c ha hb hc hs => by
          simpa only [add_comm, add_left_comm, add_assoc] using hMem a c b ha hc hb (by linarith))
        hu (lt_of_le_of_ne hw (Ne.symm h)) hv (by linarith)
        (by simpa only [add_comm, add_left_comm, add_assoc] using hx')
    have hu1 : u = 1 := by linarith
    simpa [hu1, hv0, hw0] using hx'

private theorem diameter_one_of_triangle_graph {P : Set (E605 2)} {p q r : E605 2}
    (hp : vertex605 P p) (hq : vertex605 P q) (hpq : p ≠ q)
    (hVertices : ∀ x, vertex605 P x → x = p ∨ x = q ∨ x = r)
    (hpqEdge : edge605 P p q) (hprEdge : edge605 P p r) (hqrEdge : edge605 P q r) :
    diam605 P = 1 := by
  have edge_symm {a b : E605 2} (h : edge605 P a b) : edge605 P b a := by
    obtain ⟨hne,L,hL,hLe,hSegment⟩ := h
    refine ⟨hne.symm,L,hL.symm,fun z hz => hL.symm ▸ hLe z hz,fun z hz hz' => ?_⟩
    obtain ⟨t,ht₀,ht₁,hzEq⟩ := hSegment z hz (hz'.trans hL)
    refine ⟨1-t,by linarith,by linarith,?_⟩
    rw [hzEq]
    module
  let bounds : Set ℕ := {k | ∀ x y, vertex605 P x → vertex605 P y →
    ∃ d : ℕ, d ≤ k ∧ ∃ path : ℕ → E605 2, path 0 = x ∧ path d = y ∧
      (∀ i ≤ d, vertex605 P (path i)) ∧ ∀ i < d, edge605 P (path i) (path (i+1))}
  have hOne : 1 ∈ bounds := by
    intro x y hx hy
    by_cases he : x = y
    · subst y
      exact ⟨0,by omega,fun _ => x,rfl,rfl,fun _ _ => hx,fun _ h => (by omega : False).elim⟩
    have hEdge : edge605 P x y := by
      rcases hVertices x hx with rfl | rfl | rfl <;> rcases hVertices y hy with rfl | rfl | rfl
      all_goals first | exact (he rfl).elim | exact hpqEdge | exact hprEdge | exact hqrEdge |
        exact edge_symm hpqEdge | exact edge_symm hprEdge | exact edge_symm hqrEdge
    let path (i : ℕ) := if i = 0 then x else y
    refine ⟨1,le_rfl,path,by simp [path],by simp [path],fun i _ => ?_,fun i hi => ?_⟩
    · by_cases hi : i = 0 <;> simp [path, hi, hx, hy]
    · have hi0 : i = 0 := by omega
      simpa [path, hi0] using hEdge
  change sInf bounds = 1
  apply Nat.le_antisymm (Nat.sInf_le hOne)
  have hMin := Nat.sInf_mem (show bounds.Nonempty from ⟨1, hOne⟩)
  obtain ⟨d,hd,path,hx,hy,_,_⟩ := hMin p q hp hq
  have hPos : 0 < d := by
    by_contra! hNot
    have hd0 : d = 0 := by omega
    apply hpq
    exact hx.symm.trans (hd0 ▸ hy)
  omega

/-- A triangular cell is the convex hull of three points. Its three
active lines are recorded so that distinct triples give distinct cells. -/
def TriangleCellOn {n : ℕ} (a : Forms605 2 n) (b : Fin n → ℝ)
    (s : Fin n → Bool) (T : Triple n) : Prop :=
  ∃ p q r : E605 2, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
    (∀ x, x ∈ region605 a b s ↔
      ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧ x = u • p + v • q + w • r) ∧
    (∀ l, l ∈ T.val ↔ ∃ x ∈ region605 a b s, a l x = b l) ∧
    diam605 (region605 a b s) = 1

theorem exists_triangleCellOn_of_clear {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {T : Triple n} (hClear : ClearTriangle a b T) :
    ∃ s ∈ cells605 a b, TriangleCellOn a b s T := by
  classical
  obtain ⟨i, j, k, hij, hik, hjk, hT⟩ := Finset.card_eq_three.mp T.property
  have hT' : triple hij hik hjk = T := Subtype.ext hT.symm
  have hTswap : triple hjk hij.symm hik.symm = T := by
    apply Subtype.ext
    rw [hT]
    ext l
    simp [triple, or_comm, or_left_comm]
  obtain ⟨p, hp, _⟩ := hSimple.2.1 {j,k}
    (Finset.card_eq_two.mpr ⟨j,k,hjk,rfl⟩)
  obtain ⟨q, hq, _⟩ := hSimple.2.1 {i,k}
    (Finset.card_eq_two.mpr ⟨i,k,hik,rfl⟩)
  obtain ⟨r, hr, _⟩ := hSimple.2.1 {i,j}
    (Finset.card_eq_two.mpr ⟨i,j,hij,rfl⟩)
  have hpJ := hp j (by simp)
  have hpK := hp k (by simp)
  have hqI := hq i (by simp)
  have hqK := hq k (by simp)
  have hrI := hr i (by simp)
  have hrJ := hr j (by simp)
  have hpI : a i p ≠ b i := fun h =>
    (crossing_only_on_pair hSimple hjk hpJ hpK h).elim hij hik
  have hqJ : a j q ≠ b j := fun h =>
    (crossing_only_on_pair hSimple hik hqI hqK h).elim hij.symm hjk
  have hrK : a k r ≠ b k := fun h =>
    (crossing_only_on_pair hSimple hij hrI hrJ h).elim hik.symm hjk.symm
  let s (l : Fin n) : Bool := decide (a l p ≤ b l ∧ a l q ≤ b l ∧ a l r ≤ b l)
  let normal := signedNormal a s
  let offset := signedOffset b s
  have hEq (l : Fin n) (x : E605 2) : normal l x = offset l ↔ a l x = b l := by
    cases he : s l <;> simp [normal, offset, signedNormal, signedOffset, he]
  have hSigns (l : Fin n) :
      offset l ≤ normal l p ∧ offset l ≤ normal l q ∧ offset l ≤ normal l r := by
    have hUniform : (a l p ≤ b l ∧ a l q ≤ b l ∧ a l r ≤ b l) ∨
        (b l ≤ a l p ∧ b l ≤ a l q ∧ b l ≤ a l r) := by
      by_cases hIn : l ∈ T.val
      · rw [hT] at hIn
        simp only [Finset.mem_insert, Finset.mem_singleton] at hIn
        rcases hIn with rfl | rfl | rfl
        · rcases le_total (a l p) (b l) with h | h
          · exact Or.inl ⟨h, hqI.le, hrI.le⟩
          · exact Or.inr ⟨h, hqI.ge, hrI.ge⟩
        · rcases le_total (a l q) (b l) with h | h
          · exact Or.inl ⟨hpJ.le, h, hrJ.le⟩
          · exact Or.inr ⟨hpJ.ge, h, hrJ.ge⟩
        · rcases le_total (a l r) (b l) with h | h
          · exact Or.inl ⟨hpK.le, hqK.le, h⟩
          · exact Or.inr ⟨hpK.ge, hqK.ge, h⟩
      · have hOutside : l ≠ i ∧ l ≠ j ∧ l ≠ k := by simpa [hT] using hIn
        have hpL : a l p ≠ b l := fun h =>
          (crossing_only_on_pair hSimple hjk hpJ hpK h).elim hOutside.2.1 hOutside.2.2
        have hqL : a l q ≠ b l := fun h =>
          (crossing_only_on_pair hSimple hik hqI hqK h).elim hOutside.1 hOutside.2.2
        have hrL : a l r ≠ b l := fun h =>
          (crossing_only_on_pair hSimple hij hrI hrJ h).elim hOutside.1 hOutside.2.1
        have hpR := same_sign_of_side_clear hpL hrL
          (hClear hjk hij.symm hik.symm hTswap hpJ hpK hrJ hrI l hIn)
        have hrQ := same_sign_of_side_clear hrL hqL (hClear hij hik hjk hT' hrI hrJ hqI hqK l hIn)
        rcases hpR with h | h <;> rcases hrQ with h' | h'
        · exact Or.inl ⟨h.1.le, h'.2.le, h.2.le⟩
        · exact (h.2.not_ge h'.1.le).elim
        · exact (h'.1.not_ge h.2.le).elim
        · exact Or.inr ⟨h.1.le, h'.2.le, h.2.le⟩
    by_cases h : a l p ≤ b l ∧ a l q ≤ b l ∧ a l r ≤ b l
    · simp [normal, offset, signedNormal, signedOffset, s, h]
    · simpa [normal, offset, signedNormal, signedOffset, s, h] using hUniform.resolve_left h
  have hiP := lt_of_le_of_ne (hSigns i).1 (fun e => hpI ((hEq i p).mp e.symm))
  have hjQ := lt_of_le_of_ne (hSigns j).2.1 (fun e => hqJ ((hEq j q).mp e.symm))
  have hkR := lt_of_le_of_ne (hSigns k).2.2 (fun e => hrK ((hEq k r).mp e.symm))
  have hWi := (hEq i q).mpr hqI
  have hWi' := (hEq i r).mpr hrI
  have hWj := (hEq j p).mpr hpJ
  have hWj' := (hEq j r).mpr hrJ
  have hWk := (hEq k p).mpr hpK
  have hWk' := (hEq k q).mpr hqK
  have hBarycentric (x : E605 2) : x ∈ region605 a b s ↔
      ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧ x = u • p + v • q + w • r := by
    constructor
    · intro hx
      have hRegion := (mem_region_iff a b s x).mp hx
      let u := (normal i x - offset i) / (normal i p - offset i)
      let v := (normal j x - offset j) / (normal j q - offset j)
      let w := 1 - u - v
      have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr (hRegion i)) (sub_nonneg.mpr hiP.le)
      have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr (hRegion j)) (sub_nonneg.mpr hjQ.le)
      have hU : u * (normal i p - offset i) = normal i x - offset i :=
        div_mul_cancel₀ _ (sub_ne_zero.mpr hiP.ne')
      have hV : v * (normal j q - offset j) = normal j x - offset j :=
        div_mul_cancel₀ _ (sub_ne_zero.mpr hjQ.ne')
      have hSum : u + v + w = 1 := by dsimp [w]; ring
      let y := u • p + v • q + w • r
      have hNormal (l : Fin n) : normal l y = u * normal l p + v * normal l q + w * normal l r := by
        simp [y, smul_eq_mul]
      have hi : normal i x = normal i y := by
        rw [hNormal, hWi, hWi']
        linear_combination -hU - hSum * offset i
      have hj : normal j x = normal j y := by
        rw [hNormal, hWj, hWj']
        linear_combination -hV - hSum * offset j
      have hxy : x = y := by
        apply sub_eq_zero.mp
        apply zero_of_two_kernels hSimple hij
        · rw [map_sub]
          cases e : s i <;> simp [normal, signedNormal, e] at hi <;> simp [hi]
        · rw [map_sub]
          cases e : s j <;> simp [normal, signedNormal, e] at hj <;> simp [hj]
      have hAtK : offset k ≤ u * offset k + v * offset k + w * normal k r := by
        simpa only [normal, offset, hxy, hNormal, hWk, hWk'] using hRegion k
      have hw : 0 ≤ w := by
        by_contra! hNeg
        have hProduct := mul_neg_of_neg_of_pos hNeg (sub_pos.mpr hkR)
        nlinarith [congrArg (fun z : ℝ => z * offset k) hSum]
      exact ⟨u, v, w, hu, hv, hw, hSum, hxy⟩
    · rintro ⟨u, v, w, hu, hv, hw, hSum, rfl⟩
      apply (mem_region_iff a b s _).mpr
      intro l
      have hUsed := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hSigns l).1 hu)
        (mul_le_mul_of_nonneg_left (hSigns l).2.1 hv)) (mul_le_mul_of_nonneg_left (hSigns l).2.2 hw)
      change offset l ≤ normal l (u • p + v • q + w • r)
      rw [map_add, map_add, map_smul, map_smul, map_smul]
      simp only [smul_eq_mul]
      nlinarith [congrArg (fun z : ℝ => z * offset l) hSum]
  have hStrict (l : Fin n) :
      offset l < normal l p ∨ offset l < normal l q ∨ offset l < normal l r := by
    by_cases hl : l = j ∨ l = k
    · rcases hl with rfl | rfl
      · exact Or.inr (Or.inl hjQ)
      · exact Or.inr (Or.inr hkR)
    · have hn : a l p ≠ b l := fun h => hl (crossing_only_on_pair hSimple hjk hpJ hpK h)
      exact Or.inl (lt_of_le_of_ne (hSigns l).1 (fun e => hn ((hEq l p).mp e.symm)))
  have hCenter (l : Fin n) :
      offset l < normal l ((1/3 : ℝ) • p + (1/3 : ℝ) • q + (1/3 : ℝ) • r) := by
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul]
    obtain ⟨hP,hQ,hR⟩ := hSigns l
    rcases hStrict l with h | h | h <;> linarith
  have hBound : bounded605 (region605 a b s) := by
    refine ⟨∑ l : Fin 2, (|p l| + |q l| + |r l|), fun x hx l => ?_⟩
    obtain ⟨u,v,w,hu,hv,hw,hs,rfl⟩ := (hBarycentric x).mp hx
    have hp' := mul_le_of_le_one_left (abs_nonneg (p l)) (show u ≤ 1 by linarith)
    have hq' := mul_le_of_le_one_left (abs_nonneg (q l)) (show v ≤ 1 by linarith)
    have hr' := mul_le_of_le_one_left (abs_nonneg (r l)) (show w ≤ 1 by linarith)
    have hTriangle :=
      (abs_add_le (u * p l + v * q l) (w * r l)).trans
        (add_le_add (abs_add_le (u * p l) (v * q l)) le_rfl)
    simp only [abs_mul, abs_of_nonneg hu, abs_of_nonneg hv, abs_of_nonneg hw] at hTriangle
    change |u * p l + v * q l + w * r l| ≤ _
    calc
      _ ≤ |p l| + |q l| + |r l| := hTriangle.trans (add_le_add (add_le_add hp' hq') hr')
      _ ≤ _ := Finset.single_le_sum
        (f := fun j : Fin 2 => |p j| + |q j| + |r j|)
        (fun j _ => by positivity) (Finset.mem_univ l)
  have hpq : p ≠ q := fun h => hpI (h ▸ hqI)
  have hpr : p ≠ r := fun h => hpI (h ▸ hrI)
  have hqr : q ≠ r := fun h => hqJ (h ▸ hrJ)
  have hpMem := (hBarycentric p).mpr ⟨1,0,0,by norm_num,by norm_num,by norm_num,by norm_num,by simp⟩
  have hqMem := (hBarycentric q).mpr ⟨0,1,0,by norm_num,by norm_num,by norm_num,by norm_num,by simp⟩
  have hrMem := (hBarycentric r).mpr ⟨0,0,1,by norm_num,by norm_num,by norm_num,by norm_num,by simp⟩
  refine ⟨s, ?_, p, q, r, hpq, hpr, hqr, hBarycentric, ?_, ?_⟩
  · apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ⟨(1/3 : ℝ) • p + (1/3 : ℝ) • q + (1/3 : ℝ) • r, fun l => ?_⟩,
      hBound⟩
    have h := hCenter l
    cases e : s l <;> simp [normal, offset, signedNormal, signedOffset, e] at h ⊢ <;> linarith
  · intro l
    constructor
    · intro h
      rw [hT] at h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl
      · exact ⟨q,hqMem,hqI⟩
      · exact ⟨p,hpMem,hpJ⟩
      · exact ⟨p,hpMem,hpK⟩
    · rintro ⟨x,hx,hLine⟩
      by_contra hOut
      have hn : l ≠ i ∧ l ≠ j ∧ l ≠ k := by simpa [hT] using hOut
      have hpL := lt_of_le_of_ne (hSigns l).1 (fun e =>
        (crossing_only_on_pair hSimple hjk hpJ hpK ((hEq l p).mp e.symm)).elim hn.2.1 hn.2.2)
      have hqL := lt_of_le_of_ne (hSigns l).2.1 (fun e =>
        (crossing_only_on_pair hSimple hik hqI hqK ((hEq l q).mp e.symm)).elim hn.1 hn.2.2)
      have hrL := lt_of_le_of_ne (hSigns l).2.2 (fun e =>
        (crossing_only_on_pair hSimple hij hrI hrJ ((hEq l r).mp e.symm)).elim hn.1 hn.2.1)
      obtain ⟨u,v,w,hu,hv,hw,hSum,rfl⟩ := (hBarycentric x).mp hx
      have hEq' := (hEq l _).mpr hLine
      rw [map_add, map_add, map_smul, map_smul, map_smul] at hEq'
      simp only [smul_eq_mul] at hEq'
      have h1 := mul_nonneg hu (sub_nonneg.mpr hpL.le)
      have h2 := mul_nonneg hv (sub_nonneg.mpr hqL.le)
      have h3 := mul_nonneg hw (sub_nonneg.mpr hrL.le)
      have hZero : u * (normal l p - offset l) + v * (normal l q - offset l) +
          w * (normal l r - offset l) = 0 := by
        linear_combination hEq' - hSum * offset l
      have hu0 := (mul_eq_zero.mp (show u * (normal l p - offset l) = 0 by linarith)).resolve_right
        (sub_ne_zero.mpr hpL.ne')
      have hv0 := (mul_eq_zero.mp (show v * (normal l q - offset l) = 0 by linarith)).resolve_right
        (sub_ne_zero.mpr hqL.ne')
      have hw0 := (mul_eq_zero.mp (show w * (normal l r - offset l) = 0 by linarith)).resolve_right
        (sub_ne_zero.mpr hrL.ne')
      linarith
  · have hpqEdge := edge_of_lineSection_segment hpq ⟨hpMem,hpK⟩ ⟨hqMem,hqK⟩
        (lineSection_eq_segment hSimple hjk.symm ⟨hpMem,hpK⟩ ⟨hqMem,hqK⟩ hWj hjQ hWi hiP)
    have hprEdge := edge_of_lineSection_segment hpr ⟨hpMem,hpJ⟩ ⟨hrMem,hrJ⟩
        (lineSection_eq_segment hSimple hjk ⟨hpMem,hpJ⟩ ⟨hrMem,hrJ⟩ hWk hkR hWi' hiP)
    have hqrEdge := edge_of_lineSection_segment hqr ⟨hqMem,hqI⟩ ⟨hrMem,hrI⟩
        (lineSection_eq_segment hSimple hik ⟨hqMem,hqI⟩ ⟨hrMem,hrI⟩ hWk' hkR hWj' hjQ)
    exact diameter_one_of_triangle_graph
      (vertex_of_two_active_lines hSimple hjk hpMem hpJ hpK)
      (vertex_of_two_active_lines hSimple hik hqMem hqI hqK) hpq
      (fun _ h => vertex_only_on_corners h hpq hpr hqr hBarycentric) hpqEdge hprEdge hqrEdge

theorem triangular_cells_ncard_ge {g : ℕ} {a : Forms605 2 (g + 2)} {b : Fin (g + 2) → ℝ}
    (hSimple : simple605 a b) :
    g ≤ {s | s ∈ cells605 a b ∧ ∃ T, TriangleCellOn a b s T}.ncard := by
  classical
  let clear := {T | ClearTriangle a b T}
  let triangles := {s | s ∈ cells605 a b ∧ ∃ T, TriangleCellOn a b s T}
  choose s hCell hTriangle using fun T : clear => exists_triangleCellOn_of_clear hSimple T.property
  have hInj : Function.Injective s := by
    intro T U h
    apply Subtype.ext
    apply Subtype.ext
    ext l
    obtain ⟨_,_,_,_,_,_,_,hT,_⟩ := hTriangle T
    obtain ⟨_,_,_,_,_,_,_,hU,_⟩ := hTriangle U
    rw [hT, hU, h]
  have hImage : Set.range s ⊆ triangles := by
    rintro _ ⟨T,rfl⟩
    exact ⟨hCell T, T.val, hTriangle T⟩
  have hCount : (Set.range s).ncard = clear.ncard := by
    rw [Set.ncard_range_of_injective hInj, Set.ncard_eq_toFinset_card', Set.toFinset_card,
      Nat.card_eq_fintype_card]
  exact (clear_triangles_ncard_ge hSimple).trans (hCount ▸ Set.ncard_mono hImage)

end TriangleCrossingForms
