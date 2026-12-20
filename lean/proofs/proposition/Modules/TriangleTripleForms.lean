import TriangleCrossingForms

namespace TriangleCrossingForms

abbrev Triple (n : ℕ) := {T : Finset (Fin n) // T.card = 3}

noncomputable def triple {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : Triple n := by
  classical
  exact ⟨{i, j, k}, Finset.card_eq_three.mpr ⟨i, j, k, hij, hik, hjk, rfl⟩⟩

theorem crossing_eq_iff {n : ℕ} (slope b : Fin n → ℝ) {i j : Fin n}
    (hij : slope i ≠ slope j) (x : ℝ) :
    crossing slope i j b = x ↔ slope i * x + b i = slope j * x + b j := by
  rw [crossing_apply, div_eq_iff (sub_ne_zero.mpr hij.symm)]
  constructor <;> intro h <;> linarith

private theorem comparison_eq_zero_iff {n : ℕ} (slope b : Fin n → ℝ)
    (hSlope : Function.Injective slope) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) :
    comparison slope i j k b = 0 ↔
      ∃ x y : ℝ, ∀ p ∈ ({i, j, k} : Finset (Fin n)), y = slope p * x + b p := by
  change crossing slope i j b - crossing slope i k b = 0 ↔ _
  rw [sub_eq_zero]
  have hj := crossing_eq_iff slope b (fun h => hij (hSlope h))
  have hk := crossing_eq_iff slope b (fun h => hik (hSlope h))
  constructor
  · intro h
    let x := crossing slope i j b
    refine ⟨x, slope i * x + b i, fun p hp => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rfl
    · exact (hj x).mp rfl
    · exact (hk x).mp h.symm
  · rintro ⟨x, y, h⟩
    have hi := h i (by simp)
    exact ((hj x).mpr (hi.symm.trans (h j (by simp)))).trans
      (((hk x).mpr (hi.symm.trans (h k (by simp)))).symm)

private noncomputable def representative {n : ℕ} (T : Triple n) :
    {p : Fin n × Fin n × Fin n //
      p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧ T.val = {p.1, p.2.1, p.2.2}} :=
  Classical.choice (by
    obtain ⟨i, j, k, hij, hik, hjk, hT⟩ := Finset.card_eq_three.mp T.property
    exact ⟨⟨(i, j, k), hij, hik, hjk, hT⟩⟩)

/-- Each unordered triple has one normalized crossing comparison. -/
noncomputable def tripleForm {n : ℕ} (slope reference : Fin n → ℝ) (T : Triple n) :
    Intercepts n →ₗ[ℝ] ℝ :=
  let p := (representative T).val
  normalized slope reference p.1 p.2.1 p.2.2

/-- The reference arrangement has no concurrent triple. -/
def NoTripleCrossing {n : ℕ} (slope reference : Fin n → ℝ) : Prop :=
  ∀ ⦃i j k : Fin n⦄, i ≠ j → i ≠ k → j ≠ k →
    comparison slope i j k reference ≠ 0

theorem tripleForm_eq_normalized {n : ℕ} {slope reference : Fin n → ℝ}
    (hSlope : Function.Injective slope) (hSimple : NoTripleCrossing slope reference)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    tripleForm slope reference (triple hij hik hjk) = normalized slope reference i j k := by
  let T := triple hij hik hjk
  let p := (representative T).val
  have hp := (representative T).property
  change normalized slope reference p.1 p.2.1 p.2.2 = _
  apply normalized_eq_of_same_kernel _ _ _ _ _ _ _ _
    (hSimple hp.1 hp.2.1 hp.2.2.1) (hSimple hij hik hjk)
  intro b
  rw [comparison_eq_zero_iff slope b hSlope hp.1 hp.2.1,
    comparison_eq_zero_iff slope b hSlope hij hik, ← hp.2.2.2]
  rfl

private theorem comparison_single_ne_zero_iff {n : ℕ} {slope : Fin n → ℝ}
    (hSlope : Function.Injective slope) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (l : Fin n) :
    comparison slope i j k (Pi.single l 1) ≠ 0 ↔
      l ∈ ({i, j, k} : Finset (Fin n)) := by
  classical
  have hdj : slope j - slope i ≠ 0 := sub_ne_zero.mpr (fun h => hij (hSlope h.symm))
  have hdk : slope k - slope i ≠ 0 := sub_ne_zero.mpr (fun h => hik (hSlope h.symm))
  by_cases hli : l = i
  · subst l
    simp only [comparison, LinearMap.sub_apply, crossing_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hik.symm, sub_zero, one_div,
      sub_ne_zero, ne_eq, inv_inj, sub_left_inj, Finset.mem_insert, true_or, iff_true]
    exact fun h => hjk (hSlope h)
  by_cases hlj : l = j
  · subst l
    simp [comparison, crossing_apply, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hjk.symm, hdj]
  by_cases hlk : l = k
  · subst l
    simp [comparison, crossing_apply, Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hjk, hdk]
  · simp [comparison, crossing_apply, hli, hlj, hlk]

theorem tripleForm_support {n : ℕ} {slope reference : Fin n → ℝ}
    (hSlope : Function.Injective slope) (hSimple : NoTripleCrossing slope reference)
    (T : Triple n) (l : Fin n) :
    tripleForm slope reference T (Pi.single l 1) ≠ 0 ↔ l ∈ T.val := by
  let p := (representative T).val
  have hp := (representative T).property
  change (comparison slope p.1 p.2.1 p.2.2 reference)⁻¹ *
      comparison slope p.1 p.2.1 p.2.2 (Pi.single l 1) ≠ 0 ↔ _
  rw [mul_ne_zero_iff, and_iff_right (inv_ne_zero (hSimple hp.1 hp.2.1 hp.2.2.1))]
  exact (comparison_single_ne_zero_iff hSlope hp.1 hp.2.1 hp.2.2.1 l).trans
    (by rw [← hp.2.2.2])

theorem tripleForm_injective {n : ℕ} {slope reference : Fin n → ℝ}
    (hSlope : Function.Injective slope) (hSimple : NoTripleCrossing slope reference) :
    Function.Injective (tripleForm slope reference) := by
  classical
  intro T U h
  apply Subtype.ext
  ext l
  rw [← tripleForm_support hSlope hSimple T, ← tripleForm_support hSlope hSimple U, h]

end TriangleCrossingForms
