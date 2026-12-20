import SweepDirections
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card

namespace SweepSectorCount

open SweepDirections

def suffixSign {n : ℕ} (k i : Fin n) : Bool := decide (k ≤ i)

def negateSigns {n : ℕ} (s : Fin n → Bool) (i : Fin n) : Bool := !(s i)

/-- A suffix of the slope order and its complement index an opposite
pair of sectors. The suffix starting at zero also includes the vertical
directions, via its fixed sign pattern and the complement. -/
def sectorSign {n : ℕ} (q : Bool × Fin n) : Fin n → Bool :=
  if q.1 then suffixSign q.2 else negateSigns (suffixSign q.2)

@[simp] theorem sectorSign_opposite {n : ℕ} (e : Bool) (k : Fin n) :
    sectorSign (!e, k) = negateSigns (sectorSign (e, k)) := by
  cases e <;> funext i <;> simp [sectorSign, negateSigns]

private theorem sectorSign_injective {n : ℕ} :
    Function.Injective (sectorSign (n := n)) := by
  rintro ⟨e, k⟩ ⟨f, l⟩ h
  let last : Fin n := ⟨n - 1, by have := k.isLt; omega⟩
  have hk : k ≤ last := by change k.val ≤ n - 1; omega
  have hl : l ≤ last := by change l.val ≤ n - 1; omega
  have hSame : e = f := by
    have hLast := congrFun h last
    cases e <;> cases f <;> simp_all [sectorSign, negateSigns, suffixSign]
  subst f
  have hm : suffixSign k = suffixSign l := by
    cases e
    · funext i
      have hi := congrFun h i
      simpa [sectorSign, negateSigns] using hi
    · simpa [sectorSign] using h
  have hkl : k = l := by
    apply le_antisymm
    · have hi := congrFun hm l
      simpa [suffixSign] using hi
    · have hi := congrFun hm k
      simpa [suffixSign, eq_comm] using hi
  exact Prod.ext rfl hkl

private theorem has_suffix_or_empty {n : ℕ} (s : Fin n → Bool)
    (hSuffix : ∀ i j, i ≤ j → s i = true → s j = true) :
    (∃ k, s = suffixSign k) ∨ s = fun _ => false := by
  classical
  let P := Finset.univ.filter (fun i : Fin n => s i = true)
  by_cases h : P.Nonempty
  · let k := P.min' h
    have hk := (Finset.mem_filter.mp (Finset.min'_mem P h)).2
    left
    refine ⟨k, funext fun i => ?_⟩
    by_cases hi : k ≤ i
    · simp [suffixSign, hi, hSuffix k i hi hk]
    · have hs : s i = false := Bool.eq_false_iff.mpr fun he =>
        hi (Finset.min'_le P i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))
      simp [suffixSign, hi, hs]
  · right
    funext i
    exact Bool.eq_false_iff.mpr fun hi => h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

private theorem no_zero_normal {n : ℕ} {a : Forms605 2 n} {s : Fin n → Bool}
    {d : E605 2} (h : ∀ i, 0 < signedNormal a s i d) (i : Fin n) : a i d ≠ 0 := by
  intro hZero
  cases hs : s i <;> simpa [signedNormal, hs, hZero] using h i

private theorem sign_true_iff_neg {n : ℕ} {a : Forms605 2 n} {s : Fin n → Bool}
    {d : E605 2} (h : ∀ i, 0 < signedNormal a s i d) (i : Fin n) :
    s i = true ↔ a i d < 0 := by
  cases hs : s i
  · have hp : 0 < a i d := by simpa [signedNormal, hs] using h i
    simp [not_lt_of_ge hp.le]
  · have hp : a i d < 0 := by simpa [signedNormal, hs] using h i
    simp [hp]

private theorem opposite_direction {n : ℕ} {a : Forms605 2 n} {s : Fin n → Bool}
    {d : E605 2} (hd : ∀ i, 0 < signedNormal a s i d) :
    ∀ i, 0 < signedNormal a (negateSigns s) i (-d) := by
  intro i
  cases hs : s i <;> simpa [negateSigns, signedNormal, hs] using hd i

private theorem threshold_exists {n : ℕ} {slope : Fin n → ℝ}
    (hs : StrictMono slope) (k : Fin n) :
    ∃ t : ℝ, ∀ i, (k ≤ i → t < slope i) ∧ (i < k → slope i < t) := by
  by_cases hk : k.val = 0
  · refine ⟨slope k - 1, fun i => ⟨?_, ?_⟩⟩
    · intro hi
      have hle := hs.monotone hi
      linarith
    · intro hi
      change i.val < k.val at hi
      omega
  · let pred : Fin n := ⟨k.val - 1, by have := k.isLt; omega⟩
    have hpk : pred < k := by change k.val - 1 < k.val; omega
    have hDiff := hs hpk
    refine ⟨(slope pred + slope k) / 2, fun i => ⟨?_, ?_⟩⟩
    · intro hi
      have hle := hs.monotone hi
      linarith
    · intro hi
      have hle : i ≤ pred := by
        change i.val < k.val at hi
        change i.val ≤ k.val - 1
        omega
      have := hs.monotone hle
      linarith

private theorem suffix_realized {n : ℕ} {a : Forms605 2 n} {slope : Fin n → ℝ}
    (hs : StrictMono slope) (hGraph : ∀ i p, a i p = p 1 - slope i * p 0)
    (k : Fin n) : ∃ d : E605 2, ∀ i, 0 < signedNormal a (suffixSign k) i d := by
  obtain ⟨t, ht⟩ := threshold_exists hs k
  refine ⟨![1, t], fun i => ?_⟩
  have he : a i (![1, t] : E605 2) = t - slope i := by rw [hGraph]; simp
  by_cases hi : k ≤ i
  · simp [signedNormal, suffixSign, hi, he, (ht i).1 hi]
  · have hlt : i < k := lt_of_not_ge hi
    simp [signedNormal, suffixSign, hi, he, (ht i).2 hlt]

private theorem every_rightward_sign_is_sector {n : ℕ} (hn : 0 < n)
    {a : Forms605 2 n} {slope : Fin n → ℝ} {s : Fin n → Bool} {d : E605 2}
    (hs : StrictMono slope) (hGraph : ∀ i p, a i p = p 1 - slope i * p 0)
    (hx : 0 ≤ d 0) (hd : ∀ i, 0 < signedNormal a s i d) :
    ∃ q : Bool × Fin n, sectorSign q = s := by
  have hSuffix : ∀ i j, i ≤ j → s i = true → s j = true := by
    intro i j hij hi
    have hi' := (sign_true_iff_neg hd i).mp hi
    rw [hGraph] at hi'
    apply (sign_true_iff_neg hd j).mpr
    rw [hGraph]
    have hslope := mul_le_mul_of_nonneg_right (hs.monotone hij) hx
    linarith
  rcases has_suffix_or_empty s hSuffix with ⟨k, hk⟩ | he
  · exact ⟨(true, k), hk.symm⟩
  · refine ⟨(false, ⟨0, hn⟩), ?_⟩
    rw [he]
    funext i
    have hi : (⟨0, hn⟩ : Fin n) ≤ i := Nat.zero_le _
    simp [sectorSign, suffixSign, negateSigns, hi]

theorem every_strict_direction_has_sector_sign {n : ℕ} (hn : 0 < n)
    {a : Forms605 2 n} {slope : Fin n → ℝ} {s : Fin n → Bool} {d : E605 2}
    (hs : StrictMono slope) (hGraph : ∀ i p, a i p = p 1 - slope i * p 0)
    (hd : ∀ i, 0 < signedNormal a s i d) :
    ∃ q : Bool × Fin n, sectorSign q = s := by
  by_cases hx : 0 ≤ d 0
  · exact every_rightward_sign_is_sector hn hs hGraph hx hd
  · have hNeg : 0 ≤ (-d) 0 := by
      change 0 ≤ -d 0
      linarith
    obtain ⟨⟨e,k⟩, he⟩ := every_rightward_sign_is_sector hn hs hGraph hNeg (opposite_direction hd)
    refine ⟨(!e,k), ?_⟩
    rw [sectorSign_opposite, he]
    funext i
    simp [negateSigns]

/-- There are precisely n opposite pairs of unbounded sign regions for
nonvertical graphs with strictly ordered slopes. -/
noncomputable def unboundedSectorEquiv {n : ℕ} (hn : 0 < n)
    {a : Forms605 2 n} {b : Fin n → ℝ} {slope : Fin n → ℝ}
    (hSimple : simple605 a b) (hs : StrictMono slope)
    (hGraph : ∀ i p, a i p = p 1 - slope i * p 0) :
    Bool × Fin n ≃ {s : Fin n → Bool // ¬ bounded605 (region605 a b s)} := by
  let f : Bool × Fin n → {s : Fin n → Bool // ¬ bounded605 (region605 a b s)} :=
    fun q => ⟨sectorSign q, (unbounded_iff_has_strict_direction hn hSimple).mpr (by
      obtain ⟨d, hd⟩ := suffix_realized hs hGraph q.2
      rcases q with ⟨_ | _, k⟩
      · exact ⟨-d, opposite_direction hd⟩
      · exact ⟨d, hd⟩)⟩
  refine Equiv.ofBijective f ⟨fun _ _ h => sectorSign_injective (congrArg Subtype.val h), ?_⟩
  intro s
  obtain ⟨d, hd⟩ := strict_direction_of_unbounded hSimple s.property
  obtain ⟨q,h⟩ := every_strict_direction_has_sector_sign hn hs hGraph hd
  exact ⟨q, Subtype.ext h⟩

theorem card_unbounded_regions {n : ℕ} (hn : 0 < n)
    {a : Forms605 2 n} {b : Fin n → ℝ} {slope : Fin n → ℝ}
    (hSimple : simple605 a b) (hs : StrictMono slope)
    (hGraph : ∀ i p, a i p = p 1 - slope i * p 0) :
    Nat.card {s : Fin n → Bool // ¬ bounded605 (region605 a b s)} = 2 * n := by
  rw [← Nat.card_congr (unboundedSectorEquiv hn hSimple hs hGraph)]
  simp [Nat.card_eq_fintype_card]

end SweepSectorCount
