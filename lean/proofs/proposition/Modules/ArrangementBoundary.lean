import ArrangementSections
import Mathlib.Analysis.Normed.Module.Connected

namespace ArrangementBoundary

open SweepDirections SweepExposedSegment ArrangementSections
open Set

def boundary {n : ℕ} (a : Forms605 2 n) (b : Fin n → ℝ) (s : Fin n → Bool) :
    Set (E605 2) :=
  ⋃ i, lineSection a b s i

theorem mem_boundary {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    {s : Fin n → Bool} {y : E605 2} :
    y ∈ boundary a b s ↔ y ∈ region605 a b s ∧ ∃ i, a i y = b i := by
  simp [boundary,lineSection,exists_and_left]

private theorem exists_negative_normal {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    {s : Fin n → Bool} (hb : bounded605 (region605 a b s))
    (hNonempty : (region605 a b s).Nonempty) {d : E605 2} (hd : d ≠ 0) :
    ∃ i, signedNormal a s i d < 0 := by
  by_contra! h
  have hCoord : ∃ j : Fin 2, d j ≠ 0 := by
    by_contra! hZero
    apply hd
    funext j
    exact hZero j
  obtain ⟨j,hj⟩ := hCoord
  let f (x : E605 2) := x j * d j
  have hContinuous : Continuous f := (continuous_apply j).mul continuous_const
  obtain ⟨p,hp,hMax⟩ := (isCompact_region hb).exists_isMaxOn hNonempty hContinuous.continuousOn
  have hNext : p + d ∈ region605 a b s := by
    apply (mem_region_iff a b s _).mpr
    intro i
    rw [map_add]
    exact ((mem_region_iff a b s p).mp hp i).trans (le_add_of_nonneg_right (h i))
  have he := hMax hNext
  change (p j + d j) * d j ≤ p j * d j at he
  nlinarith [sq_pos_of_ne_zero hj]

/-- Radial projection from a strict interior point parametrizes the
boundary by the nonzero directions in the plane. -/
theorem boundary_isPathConnected {n : ℕ} (hn : 0 < n)
    {a : Forms605 2 n} {b : Fin n → ℝ} {s : Fin n → Bool}
    (hb : bounded605 (region605 a b s)) {x : E605 2}
    (hx : ∀ i, if s i then a i x < b i else b i < a i x) :
    IsPathConnected (boundary a b s) := by
  classical
  let f := signedNormal a s
  let c := signedOffset b s
  let slack (i : Fin n) := f i x - c i
  have hSlack (i : Fin n) : 0 < slack i := by
    apply sub_pos.mpr
    specialize hx i
    cases he : s i <;> simpa [f,c,signedNormal,signedOffset,he] using hx
  have hxRegion : x ∈ region605 a b s :=
    (mem_region_iff a b s x).mpr (fun i => (sub_pos.mp (hSlack i)).le)
  let score (i : Fin n) (d : E605 2) := -f i d / slack i
  have hUniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  let ρ (d : E605 2) := Finset.univ.sup' hUniv (fun i => score i d)
  have hLe (i : Fin n) (d : E605 2) : score i d ≤ ρ d :=
    Finset.le_sup' (fun i => score i d) (Finset.mem_univ i)
  have hTop (d : E605 2) : ∃ i, ρ d = score i d := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' hUniv (fun i => score i d)
    exact ⟨i,hi⟩
  have hPos (d : E605 2) (hd : d ≠ 0) : 0 < ρ d := by
    obtain ⟨i,hi⟩ := exists_negative_normal hb ⟨x,hxRegion⟩ hd
    exact (div_pos (neg_pos.mpr hi) (hSlack i)).trans_le (hLe i d)
  have hContinuous : Continuous ρ := Continuous.finset_sup'_apply hUniv
    (fun i _ => ((f i).continuous_of_finiteDimensional.neg).div_const _)
  let ray (d : E605 2) := x + (ρ d)⁻¹ • d
  let directions := ({0} : Set (E605 2))ᶜ
  have hRayContinuous : ContinuousOn ray directions := by
    have hInv : ContinuousOn (fun d => (ρ d)⁻¹) directions :=
      hContinuous.continuousOn.inv₀ (fun d hd => (hPos d (by simpa [directions] using hd)).ne')
    exact continuousOn_const.add (hInv.smul continuousOn_id)
  have hRank : 1 < Module.rank ℝ (E605 2) := by
    change 1 < Module.rank ℝ (Fin 2 → ℝ)
    rw [rank_fin_fun]
    norm_num
  have hPath : IsPathConnected directions := isPathConnected_compl_singleton_of_one_lt_rank hRank _
  have hImage : ray '' directions = boundary a b s := by
    apply Subset.antisymm
    · rintro _ ⟨d,hd,rfl⟩
      have hρ := hPos d (by simpa [directions] using hd)
      have hWeak (i : Fin n) : c i ≤ f i (ray d) := by
        have hRaw := (div_le_iff₀ (hSlack i)).mp (hLe i d)
        have hScaled := mul_le_mul_of_nonneg_left hRaw (inv_nonneg.mpr hρ.le)
        rw [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul] at hScaled
        change c i ≤ f i (x + (ρ d)⁻¹ • d)
        rw [map_add,map_smul,smul_eq_mul]
        dsimp [slack] at hScaled
        linarith
      obtain ⟨i,hi⟩ := hTop d
      have hRaw := (eq_div_iff (hSlack i).ne').mp hi
      have hScaled := congrArg ((ρ d)⁻¹ * ·) hRaw
      rw [← mul_assoc,inv_mul_cancel₀ hρ.ne',one_mul] at hScaled
      have hEq : f i (ray d) = c i := by
        change f i (x + (ρ d)⁻¹ • d) = c i
        rw [map_add,map_smul,smul_eq_mul]
        dsimp [slack] at hScaled
        linarith
      refine mem_boundary.mpr ⟨(mem_region_iff a b s _).mpr hWeak,i,?_⟩
      cases he : s i <;> simpa [f,c,signedNormal,signedOffset,he] using hEq
    · intro y hy
      obtain ⟨hy,i,hi⟩ := mem_boundary.mp hy
      have hEq : f i y = c i := by
        cases he : s i <;> simpa [f,c,signedNormal,signedOffset,he] using hi
      let d := y - x
      have hd : d ≠ 0 := by
        intro h
        have he : y = x := sub_eq_zero.mp h
        have hNot := hSlack i
        rw [he] at hEq
        exact hNot.ne' (sub_eq_zero.mpr hEq)
      have hScore (j : Fin n) : score j d ≤ 1 := by
        apply (div_le_iff₀ (hSlack j)).mpr
        have hY := (mem_region_iff a b s y).mp hy j
        dsimp [d,slack]
        rw [map_sub]
        linarith
      have hAt : score i d = 1 := by
        apply (div_eq_iff (hSlack i).ne').mpr
        dsimp [d,slack]
        rw [map_sub]
        linarith
      have hρ : ρ d = 1 :=
        le_antisymm (Finset.sup'_le hUniv _ (fun j _ => hScore j)) (hAt ▸ hLe i d)
      refine ⟨d,by simpa [directions] using hd,?_⟩
      dsimp only [ray]
      rw [hρ,inv_one,one_smul]
      dsimp [d]
      module
  rw [← hImage]
  exact hPath.image' hRayContinuous

end ArrangementBoundary
