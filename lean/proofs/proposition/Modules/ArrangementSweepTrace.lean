import SweepDirections
import SweepTrace
import SweepGapSigns

namespace ArrangementSweepTrace

open SweepDirections SweepAdjacentSwap

private theorem exists_sorted_enumeration {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (hf : Function.Injective f) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, StrictMono (f ∘ e) := by
  let base := (Fintype.equivFin ι).symm
  obtain ⟨order, hOrder⟩ := exists_sorted_order (f ∘ base) (hf.comp base.injective)
  exact ⟨order.trans base, hOrder⟩

/-- Each unbounded sector of a simple planar arrangement admits a real
coordinate sweep whose crossing word is an adjacent-swap sequence with
reversed endpoint orders and no repeated line pair. -/
theorem exists_trace {g : ℕ} {a : Forms605 2 (g + 2)} {b : Fin (g + 2) → ℝ}
    {s : Fin (g + 2) → Bool} (hSimple : simple605 a b)
    (hu : ¬ bounded605 (region605 a b s)) :
    ∃ (d e : E605 2) (horizontal vertical : E605 2 →ₗ[ℝ] ℝ)
      (m : ℕ) (event : Fin m ≃ CrossingIndex (g + 2)) (sample : Fin (m + 1) → ℝ)
      (rank : Fin m → Fin (g + 1))
      (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2))),
      (∀ i, 0 < signedNormal a s i d) ∧
      (∀ i, a i d ≠ 0) ∧ horizontal d = 0 ∧ horizontal e = 1 ∧
      (∀ p, p = horizontal p • e + vertical p • d) ∧
      Function.Injective (horizontal ∘ crossingPoint hSimple) ∧
      (∀ t, order t.succ = (SweepOrder.swapAt (rank t)).trans (order t.castSucc)) ∧
      (∀ i, order (Fin.last m) i = order 0 i.rev) ∧
      Function.Injective (SweepOrder.crossingLabels rank order) ∧
      (∀ t, SweepOrder.crossingLabels rank order t = (event t).val) ∧
      (∀ k, StrictMono (heightAt (fun i => -(a i e) / a i d) (fun i => b i / a i d)
        (sample k) ∘ order k)) ∧
      (∀ (k : Fin (m + 1)) (t : Fin m),
        (t.val < k.val → horizontal (crossingPoint hSimple (event t)) < sample k) ∧
        (k.val ≤ t.val → sample k < horizontal (crossingPoint hSimple (event t)))) ∧
      ∀ cut : Fin (g + 1),
        ¬ bounded605 (region605 a b (SweepGapSigns.gapSigns a d (order 0) cut)) ∧
        ¬ bounded605 (region605 a b (SweepGapSigns.gapSigns a d (order (Fin.last m)) cut)) := by
  classical
  obtain ⟨d, e, h, v, hd, hDir, hdX, heX, hFrame, hProject⟩ :=
    exists_sweep_frame (by omega) hSimple hu
  let slope (i : Fin (g + 2)) := -(a i e) / a i d
  let offset (i : Fin (g + 2)) := b i / a i d
  have hSlope : Function.Injective slope := sweep_slopes_injective hSimple e d h heX hdX hDir
  have hEquation (i : Fin (g + 2)) (x y : ℝ) :
      a i (x • e + y • d) = b i ↔ y = heightAt slope offset x i := by
    have hHeight : heightAt slope offset x i = (b i - x * a i e) / a i d := by
      unfold heightAt slope offset
      field_simp [hDir i]
      ring
    rw [hHeight, eq_div_iff (hDir i)]
    simp only [map_add, map_smul, smul_eq_mul]
    constructor <;> intro hz <;> linarith
  let times : CrossingIndex (g + 2) → ℝ := h ∘ crossingPoint hSimple
  let m := Fintype.card (CrossingIndex (g + 2))
  obtain ⟨event, hSorted⟩ := exists_sorted_enumeration times hProject
  let time : Fin m → ℝ := times ∘ event
  have hPair (T : CrossingIndex (g + 2)) :
      ∃ i j, slope j < slope i ∧ T.val = {i, j} := by
    obtain ⟨i, j, hi, he⟩ := Finset.card_eq_two.mp T.property
    rcases lt_or_gt_of_ne (fun hz => hi (hSlope hz)) with hlt | hgt
    · exact ⟨j, i, hlt, he.trans (Finset.pair_comm _ _)⟩
    · exact ⟨i, j, hgt, he⟩
  choose left right hLocalSlope hLabels using fun t : Fin m => hPair (event t)
  have hCross (t : Fin m) :
      heightAt slope offset (time t) (left t) = heightAt slope offset (time t) (right t) := by
    let p := crossingPoint hSimple (event t)
    have hFor (i : Fin (g + 2)) (hi : i ∈ (event t).val) :
        v p = heightAt slope offset (time t) i := by
      apply (hEquation i _ _).mp
      change a i (h p • e + v p • d) = b i
      rw [← hFrame p]
      exact crossingPoint_on_lines hSimple (event t) i hi
    exact (hFor _ (by simp [hLabels t])).symm.trans (hFor _ (by simp [hLabels t]))
  have hComplete (x : ℝ) (i j : Fin (g + 2)) (hij : i ≠ j)
      (he : heightAt slope offset x i = heightAt slope offset x j) :
      ∃ t, time t = x ∧ ((i = left t ∧ j = right t) ∨ (i = right t ∧ j = left t)) := by
    let T : CrossingIndex (g + 2) :=
      ⟨{i, j}, Finset.card_eq_two.mpr ⟨i, j, hij, rfl⟩⟩
    let p := x • e + heightAt slope offset x i • d
    have hp : p = crossingPoint hSimple T := by
      apply eq_crossingPoint
      intro k hk
      change k ∈ ({i, j} : Finset (Fin (g + 2))) at hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact (hEquation _ _ _).mpr rfl
      · exact (hEquation _ _ _).mpr he
    let t := event.symm T
    have hT : event t = T := event.apply_symm_apply T
    have ht : time t = x := by
      change h (crossingPoint hSimple (event t)) = x
      rw [hT, ← hp]
      simp [p, smul_eq_mul, heX, hdX]
    refine ⟨t, ht, ?_⟩
    have hSet : ({i, j} : Finset (Fin (g + 2))) = {left t, right t} := by
      change T.val = _
      rw [← hT, hLabels t]
    have hi : i = left t ∨ i = right t := by
      have hm : i ∈ ({i, j} : Finset (Fin (g + 2))) := by simp
      simpa [hSet] using hm
    have hj : j = left t ∨ j = right t := by
      have hm : j ∈ ({i, j} : Finset (Fin (g + 2))) := by simp
      simpa [hSet] using hm
    rcases hi with h₁ | h₁ <;> rcases hj with h₂ | h₂ <;>
      first | exact Or.inl ⟨h₁,h₂⟩ | exact Or.inr ⟨h₁,h₂⟩ |
        exact (hij (h₁.trans h₂.symm)).elim
  have hm : 0 < m := by
    have hNe : (0 : Fin (g + 2)) ≠ 1 := by
      intro he
      have hv := congrArg Fin.val he
      simp at hv
    let T : CrossingIndex (g + 2) := ⟨{0, 1}, Finset.card_eq_two.mpr ⟨0, 1, hNe, rfl⟩⟩
    exact Nat.zero_lt_of_lt (event.symm T).isLt
  obtain ⟨rank, order, sample, hStep, hRev, hOnce, hPairs, hOrder, hSamples, hSlopeStart, hSlopeEnd⟩ :=
    SweepTrace.exists_ordered_trace hm slope offset hSlope time hSorted left right hCross
      hLocalSlope hComplete
  refine ⟨d, e, h, v, m, event, sample, rank, order, hd, hDir, hdX, heX, hFrame, hProject,
    hStep, hRev, hOnce, fun t => (hPairs t).trans (hLabels t).symm, hOrder, hSamples, fun cut => ?_⟩
  constructor
  · apply (SweepGapSigns.gap_region_unbounded_of_slope_order a b e d hDir (-1) (order 0) cut ?_).2
    intro i j hij
    have he := hSlopeStart hij
    change slope (order 0 j) < slope (order 0 i) at he
    change (-1) * slope (order 0 i) < (-1) * slope (order 0 j)
    linarith
  · apply (SweepGapSigns.gap_region_unbounded_of_slope_order a b e d hDir 1 (order (Fin.last m)) cut ?_).2
    intro i j hij
    simpa only [Function.comp_apply, one_mul] using hSlopeEnd hij

end ArrangementSweepTrace
