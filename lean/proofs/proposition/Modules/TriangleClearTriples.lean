import TriangleTripleForms
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.Dual.Basis

namespace TriangleCrossingForms

/-- Every side has an open interval between its two end crossings
that is free of crossings with lines outside the triple. -/
def SideClear {n : ℕ} (slope reference : Fin n → ℝ) (T : Triple n) : Prop :=
  ∀ ⦃i j k : Fin n⦄ (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k),
    triple hij hik hjk = T → ∀ l ∉ T.val,
      ¬ ((crossing slope i j reference < crossing slope i l reference ∧
          crossing slope i l reference < crossing slope i k reference) ∨
        (crossing slope i k reference < crossing slope i l reference ∧
          crossing slope i l reference < crossing slope i j reference))

private noncomputable def coefficients (n : ℕ) :
    (Intercepts n →ₗ[ℝ] ℝ) ≃ₗ[ℝ] Intercepts n :=
  (Pi.basisFun ℝ (Fin n)).toDualEquiv.symm

private theorem sideClear_of_extreme {n : ℕ} {slope reference : Fin n → ℝ}
    (hSlope : Function.Injective slope) (hSimple : NoTripleCrossing slope reference)
    {T : Triple n}
    (hExtreme : coefficients n (tripleForm slope reference T) ∈
      (convexHull ℝ (Set.range (coefficients n ∘ tripleForm slope reference))).extremePoints ℝ) :
    SideClear slope reference T := by
  classical
  intro i j k hij hik hjk hT l hl hBetween
  subst T
  have hNot : l ≠ i ∧ l ≠ j ∧ l ≠ k := by
    simpa [triple] using hl
  let T₁ := triple hij hNot.1.symm hNot.2.1.symm
  let T₂ := triple hNot.1.symm hik hNot.2.2
  let vector := coefficients n ∘ tripleForm slope reference
  have hInj : Function.Injective vector :=
    (coefficients n).injective.comp (tripleForm_injective hSlope hSimple)
  obtain ⟨u, v, hu, hv, huv, hsplit⟩ := normalized_split_of_between slope reference i j k l hBetween
  rw [← tripleForm_eq_normalized hSlope hSimple hij hik hjk,
    ← tripleForm_eq_normalized hSlope hSimple hij hNot.1.symm hNot.2.1.symm,
    ← tripleForm_eq_normalized hSlope hSimple hNot.1.symm hik hNot.2.2] at hsplit
  have hSegment : vector (triple hij hik hjk) ∈ openSegment ℝ (vector T₁) (vector T₂) := by
    refine ⟨u, v, hu, hv, huv, ?_⟩
    simpa only [vector, Function.comp_apply, map_add, map_smul] using
      (congrArg (coefficients n) hsplit).symm
  have hEq := (mem_extremePoints.mp hExtreme).2 _ (subset_convexHull ℝ _ ⟨T₁, rfl⟩)
    _ (subset_convexHull ℝ _ ⟨T₂, rfl⟩) hSegment
  have hEqTriple : T₁ = triple hij hik hjk := hInj hEq.1
  apply hl
  rw [← hEqTriple]
  simp [T₁, triple]

/-- A simple arrangement of g+2 graphs has at least g distinct triples
whose three sides are free of crossings with other lines. -/
theorem sideClear_triples_ncard_ge {g : ℕ} {slope reference : Fin (g + 2) → ℝ}
    (hSlope : Function.Injective slope) (hSimple : NoTripleCrossing slope reference) :
    g ≤ {T : Triple (g + 2) | SideClear slope reference T}.ncard := by
  classical
  let equiv := coefficients (g + 2)
  let vector := equiv ∘ tripleForm slope reference
  let forms := Set.range vector
  let hull := convexHull ℝ forms
  let extreme := hull.extremePoints ℝ
  let clear := {T : Triple (g + 2) | SideClear slope reference T}
  have hFiniteForms : forms.Finite := Set.finite_range vector
  have hExtSub : extreme ⊆ forms := extremePoints_convexHull_subset
  have hFiniteExtreme : extreme.Finite := hFiniteForms.subset hExtSub
  have hHullEq : convexHull ℝ extreme = hull := by
    rw [← (hFiniteExtreme.isCompact_convexHull ℝ).isClosed.closure_eq]
    exact closure_convexHull_extremePoints (hFiniteForms.isCompact_convexHull ℝ)
      (convex_convexHull ℝ forms)
  have hSubSpan : forms ⊆ Submodule.span ℝ extreme := by
    intro x hx
    have h : x ∈ convexHull ℝ extreme := hHullEq ▸ subset_convexHull ℝ forms hx
    exact convexHull_min Submodule.subset_span (Submodule.span ℝ extreme).convex h
  have h01 : (0 : Fin (g + 2)) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  have h0 (k : Fin g) : (0 : Fin (g + 2)) ≠ k.succ.succ := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  have h1 (k : Fin g) : (1 : Fin (g + 2)) ≠ k.succ.succ := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  let anchor := fun k : Fin g => equiv (comparison slope 0 1 k.succ.succ)
  have hAnchor := (anchored_comparisons_independent slope hSlope).map' equiv.toLinearMap
    (LinearMap.ker_eq_bot.mpr equiv.injective)
  have hSpan : Set.range anchor ⊆ Submodule.span ℝ extreme := by
    rintro _ ⟨k, rfl⟩
    let T := triple h01 (h0 k) (h1 k)
    let weight := comparison slope 0 1 k.succ.succ reference
    have hWeight : weight ≠ 0 := hSimple h01 (h0 k) (h1 k)
    have hScale : weight • vector T = anchor k := by
      change weight • equiv (tripleForm slope reference T) = _
      rw [tripleForm_eq_normalized hSlope hSimple h01 (h0 k) (h1 k), ← map_smul]
      change equiv (weight • (weight⁻¹ • comparison slope 0 1 k.succ.succ)) = anchor k
      rw [smul_smul, mul_inv_cancel₀ hWeight, one_smul]
    rw [← hScale]
    exact Submodule.smul_mem _ _ (hSubSpan ⟨T, rfl⟩)
  let := hFiniteExtreme.fintype
  have hRank : g ≤ extreme.ncard := by
    have h := linearIndependent_le_span_aux' anchor hAnchor extreme hSpan
    simpa only [Fintype.card_fin, Set.ncard_eq_toFinset_card', Set.toFinset_card] using h
  have hExtremeClear : extreme ⊆ vector '' clear := by
    intro x hx
    obtain ⟨T, rfl⟩ := hExtSub hx
    exact ⟨T, sideClear_of_extreme hSlope hSimple hx, rfl⟩
  have hInj : Function.Injective vector :=
    equiv.injective.comp (tripleForm_injective hSlope hSimple)
  have hCard := Set.ncard_le_ncard hExtremeClear ((Set.toFinite clear).image vector)
  rw [Set.ncard_image_of_injective clear hInj] at hCard
  exact hRank.trans hCard

end TriangleCrossingForms
