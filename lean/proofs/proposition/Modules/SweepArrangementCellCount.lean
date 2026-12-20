import SweepStrictPatterns
import SweepOppositePairs

namespace SweepArrangementCellCount

open SweepAdjacentSwap SweepDirections SweepGapSigns SweepGapPatternCount

private noncomputable def signsOf {g : ℕ} (a : Forms605 2 (g + 2)) (d : E605 2)
    (below : Finset (Fin (g + 2))) (i : Fin (g + 2)) : Bool :=
  if i ∈ below then decide (a i d < 0) else decide (0 < a i d)

private theorem signsOf_injective {g : ℕ} {a : Forms605 2 (g + 2)} {d : E605 2}
    (hDir : ∀ i, a i d ≠ 0) : Function.Injective (signsOf a d) := by
  intro S T he
  ext i
  have h := congrFun he i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T
  all_goals rcases lt_or_gt_of_ne (hDir i) with hn | hp
  all_goals simp_all [signsOf, not_lt_of_gt]

private theorem signsOf_surjective {g : ℕ} {a : Forms605 2 (g + 2)} {d : E605 2}
    (hDir : ∀ i, a i d ≠ 0) : Function.Surjective (signsOf a d) := by
  intro s
  refine ⟨Finset.univ.filter (fun i => s i = decide (a i d < 0)), ?_⟩
  funext i
  rcases lt_or_gt_of_ne (hDir i) with hn | hp <;> cases hs : s i
  all_goals simp [signsOf, *, not_lt_of_gt]

private theorem strict_sign_iff {g : ℕ} {a : Forms605 2 (g + 2)} {b : Fin (g + 2) → ℝ}
    (e d : E605 2) (hDir : ∀ i, a i d ≠ 0) (below : Finset (Fin (g + 2)))
    (x y : ℝ) (i : Fin (g + 2)) :
    (if signsOf a d below i then a i (x • e + y • d) < b i else b i < a i (x • e + y • d)) ↔
    (if i ∈ below then heightAt (fun j => -(a j e) / a j d) (fun j => b j / a j d) x i < y
      else y < heightAt (fun j => -(a j e) / a j d) (fun j => b j / a j d) x i) := by
  let delta := y - heightAt (fun j => -(a j e) / a j d) (fun j => b j / a j d) x i
  have hResid := residual_eq a b e d hDir i x y
  change a i (x • e + y • d) - b i = a i d * delta at hResid
  have hPos : b i < a i (x • e + y • d) ↔ 0 < a i d * delta := by rw [← hResid, sub_pos]
  have hNeg : a i (x • e + y • d) < b i ↔ a i d * delta < 0 := by rw [← hResid, sub_neg]
  have hBelow : 0 < delta ↔ _ := sub_pos
  have hAbove : delta < 0 ↔ _ := sub_neg
  by_cases hm : i ∈ below
  · rcases lt_or_gt_of_ne (hDir i) with hn | hp
    · simpa [signsOf, hm, hn, mul_neg_iff, not_lt_of_gt hn, hBelow] using hNeg
    · simpa [signsOf, hm, hp, mul_pos_iff, not_lt_of_gt hp, hBelow] using hPos
  · rcases lt_or_gt_of_ne (hDir i) with hn | hp
    · simpa [signsOf, hm, hn, mul_pos_iff, not_lt_of_gt hn, hAbove] using hPos
    · simpa [signsOf, hm, hp, mul_neg_iff, not_lt_of_gt hp, hAbove] using hNeg

private theorem unbounded_envelopes {g : ℕ}
    {a : Forms605 2 (g + 2)} {b : Fin (g + 2) → ℝ} (hSimple : simple605 a b)
    {d : E605 2} (hDir : ∀ i, a i d ≠ 0) (full : Bool) :
    ¬ bounded605 (region605 a b (signsOf a d (if full then Finset.univ else ∅))) := by
  apply (unbounded_iff_has_strict_direction (by omega) hSimple).mpr
  refine ⟨if full then d else -d, fun i => ?_⟩
  cases full <;> rcases lt_or_gt_of_ne (hDir i) with hn | hp
  all_goals simp [signedNormal, signsOf, not_lt_of_gt, *]

private theorem card_unbounded {m g : ℕ}
    {a : Forms605 2 (g + 2)} {b : Fin (g + 2) → ℝ} (hSimple : simple605 a b)
    {d : E605 2} (hDir : ∀ i, a i d ≠ 0)
    (order : Fin (m + 1) → Equiv.Perm (Fin (g + 2)))
    (hRev : ∀ i, order (Fin.last m) i = order 0 i.rev)
    (hGap : ∀ cut : Fin (g + 1),
      ¬ bounded605 (region605 a b (gapSigns a d (order 0) cut)) ∧
      ¬ bounded605 (region605 a b (gapSigns a d (order (Fin.last m)) cut))) :
    {s | ¬ bounded605 (region605 a b s)}.ncard = 2 * (g + 2) := by
  classical
  let unbounded := {s | ¬ bounded605 (region605 a b s)}
  let fromGap (side : Bool) (cut : Fin (g + 1)) :=
    belowGap (if side then order 0 else order (Fin.last m)) cut
  let fromEnvelope (side : Bool) : Finset (Fin (g + 2)) := if side then Finset.univ else ∅
  let boundary : (Bool × Fin (g + 1)) ⊕ Bool → Finset (Fin (g + 2)) :=
    Sum.elim (fun p => fromGap p.1 p.2) fromEnvelope
  have hSide (cut : Fin (g + 1)) : order 0 0 ∈ fromGap true cut := by
    simp [fromGap, mem_belowGap]
  have hOther (cut : Fin (g + 1)) : order 0 0 ∉ fromGap false cut := by
    have hAt : order (Fin.last m) (Fin.last (g + 1)) = order 0 0 := by simp [hRev]
    change order 0 0 ∉ belowGap (order (Fin.last m)) cut
    rw [← hAt, mem_belowGap, Equiv.symm_apply_apply]
    have := cut.isLt
    simp only [Fin.val_last]
    omega
  have hGapInj : Function.Injective (fun p : Bool × Fin (g + 1) => fromGap p.1 p.2) := by
    rintro ⟨p,i⟩ ⟨q,j⟩ h
    cases p <;> cases q
    · exact congrArg (Prod.mk false) (belowGap_injective _ h)
    · change fromGap false i = fromGap true j at h
      exact (hOther i (h.symm ▸ hSide j)).elim
    · change fromGap true i = fromGap false j at h
      exact (hOther j (h ▸ hSide i)).elim
    · exact congrArg (Prod.mk true) (belowGap_injective _ h)
  have hGapNeEnvelope (p : Bool × Fin (g + 1)) (side : Bool) :
      fromGap p.1 p.2 ≠ fromEnvelope side := by
    let perm := if p.1 then order 0 else order (Fin.last m)
    have hYes : perm p.2.castSucc ∈ fromGap p.1 p.2 := by simp [fromGap, perm, mem_belowGap]
    have hNo : perm p.2.succ ∉ fromGap p.1 p.2 := by simp [fromGap, perm, mem_belowGap]
    intro he
    cases side
    · exact Finset.notMem_empty _ (he ▸ hYes)
    · exact hNo (he.symm ▸ (show perm p.2.succ ∈ Finset.univ from Finset.mem_univ _))
  have hBoundary : Function.Injective boundary := by
    intro p q h
    rcases p with p | p <;> rcases q with q | q
    · exact congrArg Sum.inl (hGapInj h)
    · exact (hGapNeEnvelope p q h).elim
    · exact (hGapNeEnvelope q p h.symm).elim
    · cases p <;> cases q <;> try rfl
      all_goals
        exfalso
        have he : (∅ : Finset (Fin (g + 2))) = Finset.univ := by
          first | exact h | exact h.symm
        exact Finset.notMem_empty (0 : Fin (g + 2)) (he.symm ▸ Finset.mem_univ _)
  let region := signsOf a d ∘ boundary
  have hRegion : Function.Injective region := (signsOf_injective hDir).comp hBoundary
  have hIn : Set.range region ⊆ unbounded := by
    rintro _ ⟨p,rfl⟩
    rcases p with ⟨side,cut⟩ | side
    · have same (perm : Equiv.Perm (Fin (g + 2))) :
          signsOf a d (belowGap perm cut) = gapSigns a d perm cut := by
        funext i
        simp only [signsOf, gapSigns, mem_belowGap]
      cases side
      · change ¬ bounded605 (region605 a b (signsOf a d (belowGap (order (Fin.last m)) cut)))
        rw [same]
        exact (hGap cut).2
      · change ¬ bounded605 (region605 a b (signsOf a d (belowGap (order 0) cut)))
        rw [same]
        exact (hGap cut).1
    · exact unbounded_envelopes hSimple hDir side
  have hLower := Set.ncard_mono hIn
  rw [Set.ncard_range_of_injective hRegion, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hLower
  obtain ⟨representative,hRep⟩ := SweepOppositePairs.exists_opposite_pair_cover hSimple
  let cover : Bool × Fin (g + 2) → (Fin (g + 2) → Bool) :=
    fun p => if p.1 then representative p.2 else SweepSectorCount.negateSigns (representative p.2)
  have hSub : unbounded ⊆ Set.range cover := by
    intro s hs
    obtain ⟨i,he | he⟩ := hRep s hs
    · exact ⟨(true,i),he.symm⟩
    · exact ⟨(false,i),he.symm⟩
  have hUpper := (Set.ncard_mono hSub).trans
    (show (Set.range cover).ncard ≤ (Set.univ : Set (Bool × Fin (g + 2))).ncard from by
      rw [← Set.image_univ]
      exact Set.ncard_image_le)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin] at hUpper
  exact Nat.le_antisymm hUpper (by omega)

/-- Every frozen simple arrangement with g+2 lines has exactly
choose(g+1,2) bounded cells. -/
theorem card_bounded_cells {g : ℕ} {a : Forms605 2 (g + 2)} {b : Fin (g + 2) → ℝ}
    (hSimple : simple605 a b) : (cells605 a b).card = (g + 1).choose 2 := by
  classical
  obtain ⟨s, hs⟩ := SweepLeftCount.exists_unbounded_region a b
  obtain ⟨d,e,h,v,m,event,sample,rank,order,_,hDir,hd,he,hFrame,_,hStep,hRev,hUnique,_,
    hSort,hSample,hGap⟩ := ArrangementSweepTrace.exists_trace hSimple hs
  let slope (i : Fin (g + 2)) := -(a i e) / a i d
  let offset (i : Fin (g + 2)) := b i / a i d
  let time (t : Fin m) := h (crossingPoint hSimple (event t))
  have hComplete (x : ℝ) (i j : Fin (g + 2)) (hij : i ≠ j)
      (hCross : heightAt slope offset x i = heightAt slope offset x j) :
      ∃ t, time t = x := by
    let pair : CrossingIndex (g + 2) := ⟨{i,j},Finset.card_eq_two.mpr ⟨i,j,hij,rfl⟩⟩
    let y := heightAt slope offset x i
    let p := x • e + y • d
    have hi := residual_eq a b e d hDir i x y
    have hj := residual_eq a b e d hDir j x y
    change a i p - b i = a i d * (y - y) at hi
    change a j p - b j = a j d * (y - heightAt slope offset x j) at hj
    rw [← hCross] at hj
    have hEq : p = crossingPoint hSimple pair := by
      apply eq_crossingPoint
      intro k hk
      change k ∈ ({i,j} : Finset (Fin (g + 2))) at hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact sub_eq_zero.mp (by simpa using hi)
      · exact sub_eq_zero.mp (by simpa [y] using hj)
    refine ⟨event.symm pair, ?_⟩
    change h (crossingPoint hSimple (event (event.symm pair))) = x
    rw [Equiv.apply_symm_apply, ← hEq]
    simp [p, smul_eq_mul, he, hd]
  let feasible := {s : Fin (g + 2) → Bool | ∃ p : E605 2,
    ∀ i, if s i then a i p < b i else b i < a i p}
  let realized := {B | SweepStrictPatterns.Realized slope offset B}
  have hImage : signsOf a d '' realized = feasible := by
    apply Set.Subset.antisymm
    · rintro _ ⟨B,⟨x,y,hxy⟩,rfl⟩
      exact ⟨x • e + y • d, fun i => (strict_sign_iff e d hDir B x y i).mpr (hxy i)⟩
    · rintro s ⟨p,hp⟩
      obtain ⟨B,rfl⟩ := signsOf_surjective hDir s
      refine ⟨B,⟨h p,v p, fun i => (strict_sign_iff e d hDir B _ _ i).mp ?_⟩,rfl⟩
      rw [← hFrame p]
      exact hp i
  have hCard : feasible.ncard = (g + 3) + m := by
    rw [← hImage, Set.ncard_image_of_injective _ (signsOf_injective hDir)]
    exact SweepStrictPatterns.card_realized_patterns slope offset time sample rank order
      hSample hComplete hSort hStep hUnique
  let unbounded := {s | ¬ bounded605 (region605 a b s)}
  have hUnbounded : unbounded ⊆ feasible := by
    intro s hs
    obtain ⟨dir,hDir⟩ := strict_direction_of_unbounded hSimple hs
    exact (strict_direction_realizes_unbounded (by omega) hDir).1
  have hCell : ((cells605 a b : Finset _) : Set _) = feasible \ unbounded := by
    ext s
    simp [cells605, feasible, unbounded]
  have hCount := Set.ncard_sdiff_add_ncard_of_subset hUnbounded
  rw [← hCell, Set.ncard_coe_finset, card_unbounded hSimple hDir order hRev hGap, hCard] at hCount
  have hm : m = (g + 2).choose 2 := by
    have he := Fintype.card_congr event
    rw [Fintype.card_fin] at he
    have hEnum : Fintype.card (CrossingIndex (g + 2)) =
        ((Finset.univ : Finset (Fin (g + 2))).powersetCard 2).card :=
      Fintype.card_of_subtype _ (fun T => Finset.mem_powersetCard_univ)
    simpa [hEnum, Finset.card_powersetCard] using he
  rw [hm, show (g + 2).choose 2 = (g + 1) + (g + 1).choose 2 by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]] at hCount
  omega

end SweepArrangementCellCount
