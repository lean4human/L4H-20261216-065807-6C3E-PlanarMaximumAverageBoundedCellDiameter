import AttainingBoundedIntervals
import Mathlib.Data.Fintype.Prod

namespace AttainingArrangement

private theorem intervalSigns_injective_endpoints {m : ℕ} {a b c d : Fin m}
    (hab : a ≤ b) (hcd : c ≤ d) (he : intervalSigns a b = intervalSigns c d) :
    a = c ∧ b = d := by
  have forward (i : Fin m) (hi : a ≤ i ∧ i ≤ b) : c ≤ i ∧ i ≤ d := by
    have h := congrFun he i.succ
    simpa [intervalSigns,hi] using h.symm
  have backward (i : Fin m) (hi : c ≤ i ∧ i ≤ d) : a ≤ i ∧ i ≤ b := by
    have h := congrFun he i.succ
    simpa [intervalSigns,hi] using h
  exact ⟨le_antisymm (backward c ⟨le_rfl,hcd⟩).1 (forward a ⟨le_rfl,hab⟩).1,
    le_antisymm (forward b ⟨hab,le_rfl⟩).2 (backward d ⟨hcd,le_rfl⟩).2⟩

private theorem topSigns_ne_intervalSigns {m : ℕ} {a b : Fin m} (hab : a ≤ b) :
    topSigns m ≠ intervalSigns a b := by
  intro he
  have h := congrFun he a.succ
  simp [topSigns,intervalSigns,hab] at h

private def inner {k : ℕ} (i : Fin (k+1)) : Fin (k+3) := ⟨i.val+1,by omega⟩
private def suffix {k : ℕ} (i : Fin (k+1)) : Fin (k+3) := ⟨i.val+2,by omega⟩
private def lastLine (k : ℕ) : Fin (k+3) := ⟨k+2,by omega⟩

private theorem inner_mono {k : ℕ} : StrictMono (inner : Fin (k+1) → Fin (k+3)) := by
  intro i j h
  exact Nat.add_lt_add_right h 1

private theorem inner_lt_last {k : ℕ} (i : Fin (k+1)) : inner i < lastLine k := by
  change i.val+1 < k+2
  omega

private theorem suffix_le_last {k : ℕ} (i : Fin (k+1)) : suffix i ≤ lastLine k := by
  change i.val+2 ≤ k+2
  omega

private abbrev IncreasingPair (k : ℕ) := {p : Fin (k+1) × Fin (k+1) // p.1 < p.2}
private abbrev Internal (k : ℕ) := Fin (k+1) ⊕ IncreasingPair k
private abbrev Selected (k : ℕ) := Unit ⊕ (Internal k ⊕ Fin (k+1))

private def internalEndpoints {k : ℕ} : Internal k → Fin (k+1) × Fin (k+1) :=
  Sum.elim (fun i => (i,i)) Subtype.val

private theorem internalEndpoints_le {k : ℕ} (t : Internal k) :
    (internalEndpoints t).1 ≤ (internalEndpoints t).2 := by
  cases t with
  | inl i => exact le_rfl
  | inr p => exact p.property.le

private theorem internalEndpoints_injective {k : ℕ} :
    Function.Injective (internalEndpoints : Internal k → _) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl (congrArg Prod.fst h)
  · have he : (a,a) = b.val := h
    have hLt := b.property
    rw [← he] at hLt
    exact (lt_irrefl a hLt).elim
  · have he : a.val = (b,b) := h
    have hLt := a.property
    rw [he] at hLt
    exact (lt_irrefl b hLt).elim
  · exact congrArg Sum.inr (Subtype.ext h)

private def selectedSigns (k : ℕ) : Selected k → Fin ((k+3)+1) → Bool :=
  Sum.elim (fun _ => topSigns (k+3)) (Sum.elim
    (fun t => intervalSigns (inner (internalEndpoints t).1) (inner (internalEndpoints t).2))
    (fun i => intervalSigns (suffix i) (lastLine k)))

private theorem selectedSigns_injective (k : ℕ) : Function.Injective (selectedSigns k) := by
  intro a b he
  rcases a with a | (a | a) <;> rcases b with b | (b | b)
  · rfl
  · exact (topSigns_ne_intervalSigns (inner_mono.monotone (internalEndpoints_le b)) he).elim
  · exact (topSigns_ne_intervalSigns (suffix_le_last b) he).elim
  · exact (topSigns_ne_intervalSigns (inner_mono.monotone (internalEndpoints_le a)) he.symm).elim
  · have h := intervalSigns_injective_endpoints (inner_mono.monotone (internalEndpoints_le a))
      (inner_mono.monotone (internalEndpoints_le b)) he
    have h' := Prod.ext (inner_mono.injective h.1) (inner_mono.injective h.2)
    exact congrArg (Sum.inr ∘ Sum.inl) (internalEndpoints_injective h')
  · have h := intervalSigns_injective_endpoints (inner_mono.monotone (internalEndpoints_le a))
      (suffix_le_last b) he
    exact ((inner_lt_last (internalEndpoints a).2).ne h.2).elim
  · exact (topSigns_ne_intervalSigns (suffix_le_last a) he.symm).elim
  · have h := intervalSigns_injective_endpoints (suffix_le_last a)
      (inner_mono.monotone (internalEndpoints_le b)) he
    exact ((inner_lt_last (internalEndpoints b).2).ne h.2.symm).elim
  · have h := intervalSigns_injective_endpoints (suffix_le_last a) (suffix_le_last b) he
    have h' : a.val+2 = b.val+2 := congrArg Fin.val h.1
    exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega))

private theorem selected_mem (k : ℕ) (t : Selected k) :
    selectedSigns k t ∈ cells605 (form (k+3)) (offset (k+3)) := by
  rcases t with _ | (t | i)
  · exact top_cell (by omega)
  · exact internal_interval_cell (inner_mono.monotone (internalEndpoints_le t))
      (by simp [inner]) (by
        change (internalEndpoints t).2.val+1+1 < k+3
        have := (internalEndpoints t).2.isLt
        omega)
  · exact suffix_interval_cell (suffix_le_last i) (by simp [suffix])

private def weight (k : ℕ) : Selected k → ℕ :=
  Sum.elim (fun _ => (k+4)/2) (Sum.elim
    (Sum.elim (fun _ => 1) (fun _ => 2))
    (fun i => if i.val < k then 2 else 1))

private theorem weight_le_diameter (k : ℕ) (t : Selected k) :
    weight k t ≤ diam605 (region605 (form (k+3)) (offset (k+3)) (selectedSigns k t)) := by
  have hCell := selected_mem k t
  have hOne : 1 ≤ diam605 (region605 (form (k+3)) (offset (k+3)) (selectedSigns k t)) := by
    have h := ArrangementMeanDiameterUpper.three_le_incidentEdges (by omega) (simple (k+3)) hCell
    rw [ArrangementPolygonDiameter.diameter_eq_half_incidentEdges (by omega) (simple (k+3)) hCell]
    omega
  rcases t with _ | ((i | p) | i)
  · exact top_cell_diameter_ge (by omega)
  · exact hOne
  · exact internal_interval_diameter_ge_two (inner_mono p.property)
      (by simp [inner]) (by
        change p.val.2.val+1+1 < k+3
        have := p.val.2.isLt
        omega)
  · change (if i.val < k then 2 else 1) ≤
      diam605 (region605 (form (k+3)) (offset (k+3)) (intervalSigns (suffix i) (lastLine k)))
    by_cases hi : i.val < k
    · rw [ite_eq_left hi]
      refine suffix_interval_diameter_ge_two ?_ (by simp [suffix]) ?_
      · change i.val+2 < k+2
        omega
      · intro j
        change j.val ≤ k+2
        have := j.isLt
        omega
    · rw [ite_eq_right hi]
      exact hOne

private theorem sum_weights (k : ℕ) :
    (∑ t : Selected k, weight k t) = (k+4)/2 + (k+1) + 2*(k+1).choose 2 + (2*k+1) := by
  classical
  have hPair : Fintype.card (IncreasingPair k) = (k+1).choose 2 := by
    have h := Fintype.card_product_filter_lt (α := Fin (k+1))
    rw [Fintype.card_fin] at h
    exact (Fintype.card_of_subtype _ (fun p => by simp)).trans h
  have hSuffix : (∑ i : Fin (k+1), if i.val < k then 2 else 1) = 2*k+1 := by
    rw [Fin.sum_univ_castSucc]
    simp [Nat.mul_comm]
  simp only [weight,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rw [hSuffix]
  simp [hPair,Nat.mul_comm]
  omega

/-- The selected cells already contribute the full sum required for
attainment of the universal bound. -/
theorem diameter_sum_add_ceiling_ge (k : ℕ) :
    (k+3)*(k+2) ≤
      (∑ s ∈ cells605 (form (k+3)) (offset (k+3)),
        diam605 (region605 (form (k+3)) (offset (k+3)) s)) + (k+5)/2 := by
  classical
  let f := selectedSigns k
  let D (s : Fin ((k+3)+1) → Bool) := diam605 (region605 (form (k+3)) (offset (k+3)) s)
  have hSub : Finset.univ.image f ⊆ cells605 (form (k+3)) (offset (k+3)) := by
    rintro s hs
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hs
    exact selected_mem k t
  have hLower : (∑ t, weight k t) ≤ ∑ s ∈ cells605 (form (k+3)) (offset (k+3)), D s := by
    calc
      _ ≤ ∑ t, D (f t) := Finset.sum_le_sum (fun t _ => weight_le_diameter k t)
      _ = ∑ s ∈ Finset.univ.image f, D s :=
        (Finset.sum_image (fun t _ u _ he => selectedSigns_injective k he)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hSub (fun s _ _ => Nat.zero_le _)
  rw [sum_weights] at hLower
  have hChoose : 2*(k+1).choose 2 = (k+1)*k := by
    rw [Nat.mul_comm 2]
    simpa using (Nat.add_one_mul_choose_eq k 1).symm
  rw [hChoose] at hLower
  have hProd : (k+3)*(k+2) = (k+1)*k+4*k+6 := by ring
  rw [hProd]
  change _ ≤ (∑ s ∈ cells605 (form (k+3)) (offset (k+3)), D s) + (k+5)/2
  omega

end AttainingArrangement
