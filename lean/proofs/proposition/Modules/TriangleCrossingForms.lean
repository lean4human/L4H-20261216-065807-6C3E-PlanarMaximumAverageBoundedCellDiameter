import SweepAdjacentSwap
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace TriangleCrossingForms

abbrev Intercepts (n : ℕ) := Fin n → ℝ

/-- The abscissa of the crossing of two fixed slopes as a linear
functional of the intercepts. -/
noncomputable def crossing {n : ℕ} (slope : Fin n → ℝ) (i j : Fin n) :
    Intercepts n →ₗ[ℝ] ℝ :=
  (slope j - slope i)⁻¹ •
    ((LinearMap.proj i : Intercepts n →ₗ[ℝ] ℝ) - LinearMap.proj j)

theorem crossing_apply {n : ℕ} (slope b : Fin n → ℝ) (i j : Fin n) :
    crossing slope i j b = (b i - b j) / (slope j - slope i) := by
  simp [crossing, smul_eq_mul, div_eq_mul_inv, mul_comm]

noncomputable def comparison {n : ℕ} (slope : Fin n → ℝ) (i j k : Fin n) :
    Intercepts n →ₗ[ℝ] ℝ := crossing slope i j - crossing slope i k

noncomputable def normalized {n : ℕ} (slope reference : Fin n → ℝ) (i j k : Fin n) :
    Intercepts n →ₗ[ℝ] ℝ :=
  (comparison slope i j k reference)⁻¹ • comparison slope i j k

/-- The common kernel consists of the intercept vectors that make the
lines pass through one point. Two fixed lines supply the common crossing. -/
theorem common_kernel_iff_affine {g : ℕ} (slope b : Fin (g + 2) → ℝ)
    (hSlope : Function.Injective slope) :
    (∀ k : Fin (g + 2), k ≠ 0 → comparison slope 0 1 k b = 0) ↔
      ∃ α β : ℝ, ∀ k, b k = α + β * slope k := by
  have h01 : (0 : Fin (g + 2)) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  constructor
  · intro h
    let x := crossing slope 0 1 b
    refine ⟨b 0 + slope 0 * x, -x, fun k => ?_⟩
    by_cases hk : k = 0
    · subst k
      ring
    · have hcomp := h k hk
      change x - crossing slope 0 k b = 0 at hcomp
      have he : x = (b 0 - b k) / (slope k - slope 0) :=
        (sub_eq_zero.mp hcomp).trans (crossing_apply slope b 0 k)
      have hX := (eq_div_iff (sub_ne_zero.mpr (fun h => hk (hSlope h)))).mp he
      linarith [hX]
  · rintro ⟨α,β,hb⟩ k hk
    have hx (j : Fin (g + 2)) (hj : j ≠ 0) : crossing slope 0 j b = -β := by
      rw [crossing_apply, hb 0, hb j, div_eq_iff (sub_ne_zero.mpr (fun h => hj (hSlope h)))]
      ring
    simp [comparison, hx 1 h01.symm, hx k hk]

/-- The n−2 comparisons with the first two lines are independent.
The residual intercept at the third line isolates its coefficient. -/
theorem anchored_comparisons_independent {g : ℕ} (slope : Fin (g + 2) → ℝ)
    (hSlope : Function.Injective slope) :
    LinearIndependent ℝ (fun k : Fin g => comparison slope 0 1 k.succ.succ) := by
  classical
  apply linearIndependent_iff'.mpr
  intro indices weights hSum k hk
  have h0 : ∀ j : Fin g, j.succ.succ ≠ (0 : Fin (g + 2)) := by
    intro j e
    have he := congrArg Fin.val e
    simp at he
  have h1 : ∀ j : Fin g, j.succ.succ ≠ (1 : Fin (g + 2)) := by
    intro j e
    have he := congrArg Fin.val e
    simp at he
  let test : Intercepts (g + 2) := Pi.single k.succ.succ 1
  have hEval := congrArg (fun f : Intercepts (g + 2) →ₗ[ℝ] ℝ => f test) hSum
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    at hEval
  have hDiag : comparison slope 0 1 k.succ.succ test = (slope k.succ.succ - slope 0)⁻¹ := by
    simp [comparison, crossing_apply, test, (h0 k).symm, (h1 k).symm,
      div_eq_mul_inv]
  have hOff (j : Fin g) (hj : j ≠ k) : comparison slope 0 1 j.succ.succ test = 0 := by
    have hNe : j.succ.succ ≠ k.succ.succ := fun he => hj (Fin.succ_injective _ (Fin.succ_injective _ he))
    simp [comparison, crossing_apply, test, (h0 k).symm, (h1 k).symm, hNe]
  rw [Finset.sum_eq_single k (fun j _ hj => by rw [hOff j hj, mul_zero])
    (fun h => (h hk).elim), hDiag] at hEval
  exact (mul_eq_zero.mp hEval).resolve_right
    (inv_ne_zero (sub_ne_zero.mpr (fun he => h0 k (hSlope he))))

private theorem normalized_value {n : ℕ} (slope reference : Fin n → ℝ) (i j k : Fin n)
    (hne : comparison slope i j k reference ≠ 0) :
    normalized slope reference i j k reference = 1 := by
  simp [normalized, smul_eq_mul, inv_mul_cancel₀ hne]

/-- Normalized forms with the same zero set agree. In particular the
choice of a side of a fixed triple does not affect its normalized form
once the zero sets have been identified. -/
theorem normalized_eq_of_same_kernel {n : ℕ} (slope reference : Fin n → ℝ)
    (i j k u v w : Fin n)
    (hf : comparison slope i j k reference ≠ 0)
    (hg : comparison slope u v w reference ≠ 0)
    (hKer : ∀ b, comparison slope i j k b = 0 ↔ comparison slope u v w b = 0) :
    normalized slope reference i j k = normalized slope reference u v w := by
  let f := normalized slope reference i j k
  let g := normalized slope reference u v w
  have hf1 : f reference = 1 := normalized_value slope reference i j k hf
  have hg1 : g reference = 1 := normalized_value slope reference u v w hg
  apply LinearMap.ext
  intro b
  let x := b - f b • reference
  have hz : f x = 0 := by simp [x, smul_eq_mul, hf1]
  have hRaw : comparison slope i j k x = 0 :=
    (mul_eq_zero.mp (show (comparison slope i j k reference)⁻¹ * comparison slope i j k x = 0
      from hz)).resolve_left (inv_ne_zero hf)
  have hG : g x = 0 := by simp [g, normalized, hKer x |>.mp hRaw]
  rw [map_sub, map_smul, smul_eq_mul, hg1, mul_one] at hG
  exact (sub_eq_zero.mp hG).symm

/-- Splitting a comparison at an intermediate crossing yields a strict
convex combination of the two normalized subcomparisons. -/
theorem normalized_split_of_between {n : ℕ} (slope reference : Fin n → ℝ)
    (i j k l : Fin n)
    (hBetween :
      (crossing slope i j reference < crossing slope i l reference ∧
        crossing slope i l reference < crossing slope i k reference) ∨
      (crossing slope i k reference < crossing slope i l reference ∧
        crossing slope i l reference < crossing slope i j reference)) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u + v = 1 ∧
      normalized slope reference i j k =
        u • normalized slope reference i j l + v • normalized slope reference i l k := by
  let f := comparison slope i j k
  let f₁ := comparison slope i j l
  let f₂ := comparison slope i l k
  have hSum : f = f₁ + f₂ := by
    apply LinearMap.ext
    intro b
    simp [f, f₁, f₂, comparison]
  have hf : f reference ≠ 0 := by
    change crossing slope i j reference - crossing slope i k reference ≠ 0
    rcases hBetween with h | h
    · exact sub_ne_zero.mpr (h.1.trans h.2).ne
    · exact sub_ne_zero.mpr (h.1.trans h.2).ne'
  have hf₁ : f₁ reference ≠ 0 := by
    change crossing slope i j reference - crossing slope i l reference ≠ 0
    rcases hBetween with h | h
    · exact sub_ne_zero.mpr h.1.ne
    · exact sub_ne_zero.mpr h.2.ne'
  have hf₂ : f₂ reference ≠ 0 := by
    change crossing slope i l reference - crossing slope i k reference ≠ 0
    rcases hBetween with h | h
    · exact sub_ne_zero.mpr h.2.ne
    · exact sub_ne_zero.mpr h.1.ne'
  let u := f₁ reference / f reference
  let v := f₂ reference / f reference
  have huv : 0 < u ∧ 0 < v := by
    dsimp [u, v, f, f₁, f₂, comparison]
    rcases hBetween with h | h
    · exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr h.1) (sub_neg.mpr (h.1.trans h.2)),
        div_pos_of_neg_of_neg (sub_neg.mpr h.2) (sub_neg.mpr (h.1.trans h.2))⟩
    · exact ⟨div_pos (sub_pos.mpr h.2) (sub_pos.mpr (h.1.trans h.2)),
        div_pos (sub_pos.mpr h.1) (sub_pos.mpr (h.1.trans h.2))⟩
  refine ⟨u,v,huv.1,huv.2,?_,?_⟩
  · have hEval : f reference = f₁ reference + f₂ reference := congrArg (fun f => f reference) hSum
    change f₁ reference / f reference + f₂ reference / f reference = 1
    rw [← add_div, ← hEval, div_self hf]
  · apply LinearMap.ext
    intro b
    have hEval : f b = f₁ b + f₂ b := congrArg (fun f => f b) hSum
    change (f reference)⁻¹ * f b =
      (f₁ reference / f reference) * ((f₁ reference)⁻¹ * f₁ b) +
      (f₂ reference / f reference) * ((f₂ reference)⁻¹ * f₂ b)
    rw [hEval]
    field_simp [hf, hf₁, hf₂]

end TriangleCrossingForms
