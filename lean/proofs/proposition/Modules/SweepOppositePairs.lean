import SweepBothCounts
import SweepSectorCount

namespace SweepOppositePairs

open SweepDirections SweepAdjacentSwap SweepGapSigns SweepSectorCount SweepLeftCount

private noncomputable def restoreSigns {g : ℕ}
    (a : Forms605 2 (g + 2)) (d : E605 2) (order : Equiv.Perm (Fin (g + 2)))
    (s : Fin (g + 2) → Bool) (j : Fin (g + 2)) : Bool :=
  if a j d < 0 then !(s (order.symm j)) else s (order.symm j)

private theorem restoreSigns_negate {g : ℕ}
    (a : Forms605 2 (g + 2)) (d : E605 2) (order : Equiv.Perm (Fin (g + 2)))
    (s : Fin (g + 2) → Bool) :
    restoreSigns a d order (negateSigns s) = negateSigns (restoreSigns a d order s) := by
  funext j
  by_cases h : a j d < 0 <;> simp [restoreSigns, negateSigns, h]

/-- The unbounded regions of an arbitrary simple arrangement are
covered by one pair of opposite sign patterns per line. -/
theorem exists_opposite_pair_cover {g : ℕ} {a : Forms605 2 (g + 2)}
    {b : Fin (g + 2) → ℝ} (hSimple : simple605 a b) :
    ∃ representative : Fin (g + 2) → (Fin (g + 2) → Bool),
      ∀ s, ¬ bounded605 (region605 a b s) →
        ∃ i, s = representative i ∨ s = negateSigns (representative i) := by
  obtain ⟨_, hu⟩ := exists_unbounded_region a b
  obtain ⟨d,e,h,v,_,hDir,hdX,heX,hFrame,_⟩ := exists_sweep_frame (by omega) hSimple hu
  let slope (i : Fin (g + 2)) := -(a i e) / a i d
  obtain ⟨order, hSort⟩ := exists_sorted_order slope
    (sweep_slopes_injective hSimple e d h heX hdX hDir)
  let sortedSlope := slope ∘ order
  let normal : Forms605 2 (g + 2) := fun i =>
    LinearMap.proj 1 - sortedSlope i • LinearMap.proj 0
  have hGraph (i : Fin (g + 2)) (p : E605 2) :
      normal i p = p 1 - sortedSlope i * p 0 := by
    simp [normal, smul_eq_mul]
  refine ⟨fun i => restoreSigns a d order (sectorSign (true,i)), fun s hs => ?_⟩
  obtain ⟨u, hu⟩ := strict_direction_of_unbounded hSimple hs
  let z : E605 2 := ![h u, v u]
  let scaled : Fin (g + 2) → Bool := fun k =>
    if a (order k) d < 0 then !(s (order k)) else s (order k)
  have hNormalize (i : Fin (g + 2)) : a (order i) u = a (order i) d * normal i z := by
    have hr := residual_eq a (fun _ => 0) e d hDir (order i) (h u) (v u)
    rw [← hFrame u] at hr
    simpa [hGraph, z, heightAt, sortedSlope, slope, mul_comm (h u)] using hr
  have hStrict (i : Fin (g + 2)) : 0 < signedNormal normal scaled i z := by
    have hU := hu (order i)
    have hProd := hNormalize i
    rcases lt_or_gt_of_ne (hDir (order i)) with hd | hd <;> cases ht : s (order i)
    · have hU' : 0 < a (order i) u := by simpa [signedNormal, ht] using hU
      simp only [signedNormal, scaled, ite_eq_left hd, ht, Bool.not_false, ite_true, LinearMap.neg_apply]
      by_contra! htz
      linarith [mul_nonpos_of_nonpos_of_nonneg hd.le (by linarith : 0 ≤ normal i z)]
    · have hU' : a (order i) u < 0 := by simpa [signedNormal, ht] using hU
      simp only [signedNormal, scaled, ite_eq_left hd, ht, Bool.not_true, Bool.false_eq_true, ite_false]
      by_contra! htz
      linarith [mul_nonneg_of_nonpos_of_nonpos hd.le htz]
    · have hU' : 0 < a (order i) u := by simpa [signedNormal, ht] using hU
      simp only [signedNormal, scaled, ite_eq_right (not_lt_of_ge hd.le), ht, Bool.false_eq_true,
        ite_false]
      by_contra! htz
      linarith [mul_nonpos_of_nonneg_of_nonpos hd.le htz]
    · have hU' : a (order i) u < 0 := by simpa [signedNormal, ht] using hU
      simp only [signedNormal, scaled, ite_eq_right (not_lt_of_ge hd.le), ht, ite_true, LinearMap.neg_apply]
      by_contra! htz
      linarith [mul_nonneg hd.le (by linarith : 0 ≤ normal i z)]
  obtain ⟨⟨side,i⟩, he⟩ := every_strict_direction_has_sector_sign (by omega) hSort hGraph hStrict
  have hRestore : restoreSigns a d order scaled = s := by
    funext j
    by_cases hn : a j d < 0 <;> simp [restoreSigns, scaled, hn]
  have hS : s = restoreSigns a d order (sectorSign (side,i)) := by rw [he, hRestore]
  refine ⟨i, ?_⟩
  cases side
  · right
    have hSector : sectorSign (false,i) = negateSigns (sectorSign (true,i)) := by
      exact sectorSign_opposite true i
    rw [hS, hSector, restoreSigns_negate]
  · exact Or.inl hS

/-- The exterior-edge bound of Bremner, Deza and Xie, proved using
the two orientations of AlyciaBHZ's sweep argument. -/
theorem exterior_edges_ge_twice_lines_sub_one {g : ℕ} (hg : 2 ≤ g)
    {a : Forms605 2 (g + 2)} {b : Fin (g + 2) → ℝ} (hSimple : simple605 a b) :
    2 * (g + 1) ≤ (externalEdges hSimple).card := by
  classical
  have hFirst := SweepBothCounts.exterior_edges_ge_twice_lines_sub_three (by omega) hSimple
  have hMore : Fintype.card (Fin (g + 2)) < Fintype.card (externalEdges hSimple) := by
    simp only [Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨representative, hCover⟩ := exists_opposite_pair_cover hSimple
  have hOwner (edge : externalEdges hSimple) :
      ∃ s, externalOn hSimple s edge.val := (Finset.mem_filter.mp edge.property).2
  choose owner hOn using hOwner
  choose index hIndex using fun edge => hCover (owner edge) (hOn edge).1
  have hCollision := Fintype.not_injective_of_card_lt index hMore
  rw [Function.Injective] at hCollision
  push Not at hCollision
  obtain ⟨x,y,hEqual,hNe⟩ := hCollision
  have hOpposite : owner y = owner x ∨ owner y = negateSigns (owner x) := by
    have hy := hIndex y
    rw [← hEqual] at hy
    rcases hIndex x with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (hy.trans hx.symm)
    · exact Or.inr (by rw [hx,hy])
    · right
      rw [hx,hy]
      funext i
      simp [negateSigns]
    · exact Or.inl (hy.trans hx.symm)
  obtain ⟨d,e,h,v,_,event,sample,rank,order,hPositive,hDir,hdX,heX,hFrame,_,hStep,hRev,_,hPairs,
    hSorted,hSamples,hUnbounded⟩ := ArrangementSweepTrace.exists_trace hSimple (hOn x).1
  obtain ⟨hAbove,hBelow⟩ := SweepEnvelopeEdges.envelopeSigns_eq_or_flip hPositive
  let envelopes := SweepEnvelopeEdges.envelopeEdges hSimple d
  have hxMem : x ∈ envelopes := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, true, by simpa only [hAbove] using hOn x⟩
  have hyMem : y ∈ envelopes := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hOpposite with he | he
    · exact ⟨true, by simpa only [hAbove, ← he] using hOn y⟩
    · have hBelow' : SweepEnvelopeEdges.envelopeSigns a d false = negateSigns (owner x) := hBelow
      exact ⟨false, by rw [hBelow', ← he]; exact hOn y⟩
  have hEnvelopes := Finset.one_lt_card.mpr ⟨x,hxMem,y,hyMem,hNe⟩
  have hTotal := SweepBothCounts.count_gap_and_envelope_edges hSimple e d h v hDir hdX heX hFrame
    event sample rank order hStep hRev hPairs hSorted hSamples hUnbounded
  change 2 * g + envelopes.card ≤ _ at hTotal
  omega

end SweepOppositePairs
