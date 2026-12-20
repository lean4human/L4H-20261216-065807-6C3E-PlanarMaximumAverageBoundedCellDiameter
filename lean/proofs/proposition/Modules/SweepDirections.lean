import Target
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic

namespace SweepDirections

open Filter Set
open scoped Topology

def signedNormal {n : ℕ} (a : Forms605 2 n) (s : Fin n → Bool) (i : Fin n) :
    E605 2 →ₗ[ℝ] ℝ :=
  if s i then -(a i) else a i

def signedOffset {n : ℕ} (b : Fin n → ℝ) (s : Fin n → Bool) (i : Fin n) : ℝ :=
  if s i then -(b i) else b i

theorem mem_region_iff {n : ℕ} (a : Forms605 2 n) (b : Fin n → ℝ)
    (s : Fin n → Bool) (p : E605 2) :
    p ∈ region605 a b s ↔ ∀ i, signedOffset b s i ≤ signedNormal a s i p := by
  change (∀ i, if s i then a i p ≤ b i else b i ≤ a i p) ↔ _
  apply forall_congr'
  intro i
  cases h : s i <;> simp [signedNormal, signedOffset, h]

private theorem normal_eq_zero_iff {n : ℕ} (a : Forms605 2 n) (s : Fin n → Bool)
    (i : Fin n) (p : E605 2) :
    signedNormal a s i p = 0 ↔ a i p = 0 := by
  cases h : s i <;> simp [signedNormal, h]

theorem zero_of_two_kernels {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) {i j : Fin n} (hij : i ≠ j) {d : E605 2}
    (hi : a i d = 0) (hj : a j d = 0) : d = 0 := by
  have hCard : ({i, j} : Finset (Fin n)).card = 2 := Finset.card_eq_two.mpr ⟨i, j, hij, rfl⟩
  obtain ⟨p, hp, hUnique⟩ := hSimple.2.1 {i, j} hCard
  have hSame : p + d = p := by
    apply hUnique
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · simpa [hi] using hp k (by simp)
    · simpa [hj] using hp k (by simp)
  have hCancel : p + d = p + 0 := by simpa using hSame
  exact add_left_cancel hCancel

private theorem norm_le_of_coordinate_bounds {p : E605 2} {r : ℝ}
    (h : ∀ j, |p j| ≤ r) : ‖p‖ ≤ r :=
  (pi_norm_le_iff_of_nonempty p).mpr (fun j => by simpa [Real.norm_eq_abs] using h j)

private theorem unbounded_of_ray {P : Set (E605 2)} {p d : E605 2} (hd : d ≠ 0)
    (hRay : ∀ t : ℝ, 0 ≤ t → p + t • d ∈ P) : ¬ bounded605 P := by
  rintro ⟨r, hr⟩
  have hr0 : 0 ≤ r :=
    (abs_nonneg _).trans (hr (p + (0 : ℝ) • d) (hRay 0 le_rfl) 0)
  have hd0 : 0 < ‖d‖ := norm_pos_iff.mpr hd
  let t := (r + ‖p‖ + 1) / ‖d‖
  have ht : 0 ≤ t := div_nonneg (by positivity) hd0.le
  have hNorm := norm_le_of_coordinate_bounds (hr _ (hRay t ht))
  have hTri : ‖t • d‖ ≤ ‖p + t • d‖ + ‖p‖ := by
    simpa using norm_sub_le (p + t • d) p
  have hSize : ‖t • d‖ = r + ‖p‖ + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    exact div_mul_cancel₀ _ hd0.ne'
  linarith

private theorem weak_direction_of_unbounded {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    {s : Fin n → Bool} (hu : ¬ bounded605 (region605 a b s)) :
    ∃ d : E605 2, d ≠ 0 ∧ ∀ i, 0 ≤ signedNormal a s i d := by
  have hLarge : ∀ k : ℕ, ∃ x ∈ region605 a b s, (k : ℝ) < ‖x‖ := by
    intro k
    by_contra! h
    apply hu
    refine ⟨k, fun p hp j => ?_⟩
    exact (show |p j| ≤ ‖p‖ from by
      simpa [Real.norm_eq_abs] using
        ((pi_norm_le_iff_of_nonempty p).mp (le_rfl : ‖p‖ ≤ ‖p‖)) j).trans (h p hp)
  choose x hx hxLarge using hLarge
  let u (k : ℕ) : E605 2 := ‖x k‖⁻¹ • x k
  have hPositive (k : ℕ) : 0 < ‖x k‖ := (Nat.cast_nonneg k).trans_lt (hxLarge k)
  have hUnit (k : ℕ) : u k ∈ Metric.sphere (0 : E605 2) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    simp [u, norm_smul, inv_mul_cancel₀ (hPositive k).ne']
  obtain ⟨d, hd, ψ, hmono, hLim⟩ := (isCompact_sphere (0 : E605 2) 1).tendsto_subseq hUnit
  have hd1 : ‖d‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hd
  have hScale : Tendsto (fun k => ‖x k‖) atTop atTop :=
    tendsto_atTop_mono (fun k => (hxLarge k).le) tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun k => ‖x (ψ k)‖⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hScale.comp hmono.tendsto_atTop)
  refine ⟨d, by intro hzero; simp [hzero] at hd1, fun i => ?_⟩
  let f := signedNormal a s i
  have hf : Continuous f := f.continuous_of_finiteDimensional
  have hy : Tendsto (fun k => f (u (ψ k))) atTop (𝓝 (f d)) := hf.continuousAt.tendsto.comp hLim
  have hoff : Tendsto (fun k => ‖x (ψ k)‖⁻¹ * signedOffset b s i)
      atTop (𝓝 0) := by simpa using hInv.mul_const (signedOffset b s i)
  apply le_of_tendsto_of_tendsto' hoff hy
  intro k
  rw [show f (u (ψ k)) = ‖x (ψ k)‖⁻¹ * f (x (ψ k)) by simp [u, smul_eq_mul]]
  exact mul_le_mul_of_nonneg_left ((mem_region_iff a b s _).mp (hx (ψ k)) i)
    (inv_nonneg.mpr (hPositive (ψ k)).le)

theorem exists_unit_normal_value {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (s : Fin n → Bool) (i : Fin n) :
    ∃ e : E605 2, signedNormal a s i e = 1 := by
  have hMap : ∃ e : E605 2, a i e ≠ 0 := by
    by_contra! h
    exact hSimple.1 i (LinearMap.ext fun e => by simpa using h e)
  obtain ⟨e, he⟩ := hMap
  let f := signedNormal a s i
  have hf : f e ≠ 0 := (normal_eq_zero_iff a s i e).not.mpr he
  refine ⟨(f e)⁻¹ • e, ?_⟩
  change f ((f e)⁻¹ • e) = 1
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hf]

/-- A nonzero direction with the closed signs can lie on at most one
homogeneous line in a simple planar arrangement. A small perturbation
makes all its signs strict. -/
theorem strict_direction_of_unbounded {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    {s : Fin n → Bool} (hSimple : simple605 a b) (hu : ¬ bounded605 (region605 a b s)) :
    ∃ d : E605 2, ∀ i, 0 < signedNormal a s i d := by
  obtain ⟨d, hd, hNonneg⟩ := weak_direction_of_unbounded hu
  by_cases hpos : ∀ i, 0 < signedNormal a s i d
  · exact ⟨d, hpos⟩
  · push Not at hpos
    obtain ⟨i, hi⟩ := hpos
    have hiZero : signedNormal a s i d = 0 := hi.antisymm (hNonneg i)
    have hOther (j : Fin n) (hj : j ≠ i) : 0 < signedNormal a s j d := by
      refine lt_of_le_of_ne (hNonneg j) (Ne.symm fun hjZero => ?_)
      exact hd (zero_of_two_kernels hSimple hj ((normal_eq_zero_iff a s j d).mp hjZero)
        ((normal_eq_zero_iff a s i d).mp hiZero))
    obtain ⟨e, he⟩ := exists_unit_normal_value hSimple s i
    let eps (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
    have hEps : Tendsto eps atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
      (tendsto_atTop_mono (fun k : ℕ => le_add_of_nonneg_right (by norm_num : 0 ≤ (1 : ℝ)))
        tendsto_natCast_atTop_atTop)
    let v (k : ℕ) : E605 2 := d + eps k • e
    have hLim : Tendsto v atTop (𝓝 d) := by
      simpa [v] using tendsto_const_nhds.add (hEps.smul_const e)
    have hEventually : ∀ᶠ k : ℕ in atTop,
        ∀ j : {j : Fin n // j ≠ i}, 0 < signedNormal a s j.val (v k) := by
      apply eventually_all.mpr
      intro j
      have hCont := (signedNormal a s j.val).continuous_of_finiteDimensional
      exact (hCont.continuousAt.tendsto.comp hLim).eventually
        (lt_mem_nhds (hOther j.val j.property))
    obtain ⟨k, hk⟩ := hEventually.exists
    refine ⟨v k, fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      simp only [v, map_add, map_smul, smul_eq_mul, hiZero, he, mul_one, zero_add]
      exact inv_pos.mpr (by positivity)
    · exact hk ⟨j, hj⟩

private theorem ray_point_with_strict_signs {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    {s : Fin n → Bool} {d : E605 2} (hd : ∀ i, 0 < signedNormal a s i d) :
    ∃ p : E605 2, ∀ i, signedOffset b s i < signedNormal a s i p := by
  let c (i : Fin n) := signedOffset b s i / signedNormal a s i d
  let t := 1 + ∑ i, |c i|
  refine ⟨t • d, fun i => ?_⟩
  have hBound : |c i| ≤ ∑ j, |c j| :=
    Finset.single_le_sum (f := fun j => |c j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have ht : c i < t := by
    have hAbs := le_abs_self (c i)
    dsimp [t]
    linarith
  rw [map_smul, smul_eq_mul]
  exact (div_lt_iff₀ (hd i)).mp ht

/-- A strict homogeneous direction both realizes the strict signs of
the corresponding cell and makes its closed region unbounded. -/
theorem strict_direction_realizes_unbounded {n : ℕ} (hn : 0 < n)
    {a : Forms605 2 n} {b : Fin n → ℝ} {s : Fin n → Bool} {d : E605 2}
    (hd : ∀ i, 0 < signedNormal a s i d) :
    (∃ p : E605 2, ∀ i, if s i then a i p < b i else b i < a i p) ∧
      ¬ bounded605 (region605 a b s) := by
  obtain ⟨p, hp⟩ := ray_point_with_strict_signs (b := b) hd
  have hdNe : d ≠ 0 := by
    intro h
    have hi := hd (⟨0, hn⟩ : Fin n)
    simp [h] at hi
  refine ⟨⟨p, fun i => ?_⟩, unbounded_of_ray hdNe (p := p) (fun t ht => ?_)⟩
  · cases h : s i <;> simpa [signedNormal, signedOffset, h] using hp i
  · apply (mem_region_iff a b s _).mpr
    intro i
    rw [map_add, map_smul, smul_eq_mul]
    exact (hp i).le.trans (le_add_of_nonneg_right (mul_nonneg ht (hd i).le))

theorem unbounded_iff_has_strict_direction {n : ℕ} (hn : 0 < n)
    {a : Forms605 2 n} {b : Fin n → ℝ} {s : Fin n → Bool} (hSimple : simple605 a b) :
    ¬ bounded605 (region605 a b s) ↔ ∃ d : E605 2, ∀ i, 0 < signedNormal a s i d :=
  ⟨strict_direction_of_unbounded hSimple, fun ⟨_, hd⟩ =>
    (strict_direction_realizes_unbounded hn hd).2⟩

private theorem dense_compl_kernel (f : E605 2 →ₗ[ℝ] ℝ) (hf : f ≠ 0) :
    Dense ((f.ker : Set (E605 2))ᶜ) := by
  rw [← interior_eq_empty_iff_dense_compl, ← Set.not_nonempty_iff_eq_empty]
  intro h
  exact hf (LinearMap.ker_eq_top.mp (f.ker.eq_top_of_nonempty_interior' h))

/-- A direction in the prescribed open sector can avoid every member of
a finite family of forbidden direction lines. -/
theorem strict_direction_avoiding {n : ℕ} {ι : Type*} [Finite ι]
    {a : Forms605 2 n} {b : Fin n → ℝ}
    {s : Fin n → Bool} (hSimple : simple605 a b) (hu : ¬ bounded605 (region605 a b s))
    (forbidden : ι → E605 2 →ₗ[ℝ] ℝ) (hForbidden : ∀ i, forbidden i ≠ 0) :
    ∃ d : E605 2, (∀ i, 0 < signedNormal a s i d) ∧ ∀ i, forbidden i d ≠ 0 := by
  let good (i : ι) : Set (E605 2) := ((forbidden i).ker : Set (E605 2))ᶜ
  have hOpen (i : ι) : IsOpen (good i) := by
    have hKer : IsClosed ((forbidden i).ker : Set (E605 2)) :=
      isClosed_eq (forbidden i).continuous_of_finiteDimensional continuous_const
    exact hKer.isOpen_compl
  have hDense : Dense (⋂ i, good i) := by
    rw [← Set.sInter_range]
    apply (Set.finite_range good).dense_sInter
    · rintro _ ⟨i, rfl⟩
      exact hOpen i
    · rintro _ ⟨i, rfl⟩
      exact dense_compl_kernel (forbidden i) (hForbidden i)
  let sector : Set (E605 2) := ⋂ i, {d | 0 < signedNormal a s i d}
  have hSectorOpen : IsOpen sector :=
    isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (signedNormal a s i).continuous_of_finiteDimensional
  obtain ⟨v, hv⟩ := strict_direction_of_unbounded hSimple hu
  have hSectorInhabited : sector.Nonempty :=
    ⟨v, Set.mem_iInter.mpr hv⟩
  obtain ⟨d, hdAvoid, hdSigns⟩ := hDense.exists_mem_open hSectorOpen hSectorInhabited
  exact ⟨d, Set.mem_iInter.mp hdSigns, fun i => Set.mem_iInter.mp hdAvoid i⟩

private noncomputable def transverse (d : E605 2) : E605 2 →ₗ[ℝ] ℝ :=
  (d 0) • LinearMap.proj 1 - (d 1) • LinearMap.proj 0

private theorem transverse_apply (d x : E605 2) :
    transverse d x = d 0 * x 1 - d 1 * x 0 := by
  simp [transverse]

private theorem transverse_ne_zero {d : E605 2} (hd : d ≠ 0) : transverse d ≠ 0 := by
  intro h
  apply hd
  have hEval (j : Fin 2) := LinearMap.congr_fun h (Pi.single j (1 : ℝ))
  have h0 := hEval 1
  have h1 := hEval 0
  simp [transverse_apply] at h0 h1
  funext i
  fin_cases i
  · exact h0
  · exact h1

private theorem exists_transverse_projection {n : ℕ} {ι : Type*} [Finite ι]
    {a : Forms605 2 n} {b : Fin n → ℝ} {s : Fin n → Bool}
    (hSimple : simple605 a b) (hu : ¬ bounded605 (region605 a b s))
    (points : ι → E605 2) (hp : Function.Injective points) :
    ∃ d : E605 2, (∀ i, 0 < signedNormal a s i d) ∧
        Function.Injective (transverse d ∘ points) := by
  let bad (q : {ij : ι × ι // ij.1 ≠ ij.2}) :=
    transverse (points q.val.1 - points q.val.2)
  have hBad (q : {ij : ι × ι // ij.1 ≠ ij.2}) : bad q ≠ 0 :=
    transverse_ne_zero (sub_ne_zero.mpr fun he => q.property (hp he))
  obtain ⟨d, hd, hAvoid⟩ := strict_direction_avoiding hSimple hu bad hBad
  refine ⟨d, hd, fun i j he => ?_⟩
  by_contra hij
  apply hAvoid ⟨(i, j), hij⟩
  have hAdd : transverse d (points i - points j) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr he
  change transverse (points i - points j) d = 0
  rw [transverse_apply] at hAdd ⊢
  linarith only [hAdd]

private theorem direction_ne_zero {n : ℕ} (hn : 0 < n) {a : Forms605 2 n}
    {s : Fin n → Bool} {d : E605 2} (h : ∀ i, 0 < signedNormal a s i d) : d ≠ 0 := by
  intro he
  have hi := h (⟨0, hn⟩ : Fin n)
  simp [he] at hi

/-- A sweep in the prescribed sector can choose its vertical direction
so that distinct crossing points have distinct horizontal coordinates. -/
theorem exists_sweep_projection {n : ℕ} (hn : 0 < n) {ι : Type*} [Finite ι]
    {a : Forms605 2 n} {b : Fin n → ℝ} {s : Fin n → Bool}
    (hSimple : simple605 a b) (hu : ¬ bounded605 (region605 a b s))
    (points : ι → E605 2) (hp : Function.Injective points) :
    ∃ (d : E605 2) (horizontal : E605 2 →ₗ[ℝ] ℝ),
      (∀ i, 0 < signedNormal a s i d) ∧ horizontal ≠ 0 ∧ horizontal d = 0 ∧
        Function.Injective (horizontal ∘ points) := by
  obtain ⟨d, hd, hInj⟩ := exists_transverse_projection hSimple hu points hp
  refine ⟨d, transverse d, hd, transverse_ne_zero (direction_ne_zero hn hd), ?_, hInj⟩
  rw [transverse_apply, mul_comm (d 0), sub_self]

abbrev CrossingIndex (n : ℕ) := {T : Finset (Fin n) // T.card = 2}

noncomputable def crossingPoint {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (T : CrossingIndex n) : E605 2 :=
  Classical.choose (hSimple.2.1 T.val T.property).exists

theorem crossingPoint_on_lines {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (T : CrossingIndex n) :
    ∀ i ∈ T.val, a i (crossingPoint hSimple T) = b i :=
  Classical.choose_spec (hSimple.2.1 T.val T.property).exists

theorem eq_crossingPoint {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (T : CrossingIndex n) (p : E605 2)
    (hp : ∀ i ∈ T.val, a i p = b i) : p = crossingPoint hSimple T := by
  obtain ⟨_, _, hUnique⟩ := hSimple.2.1 T.val T.property
  exact (hUnique p hp).trans ((hUnique _ (crossingPoint_on_lines hSimple T)).symm)

private theorem crossingPoint_injective {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) : Function.Injective (crossingPoint hSimple) := by
  intro T U h
  by_contra hNe
  have hCard : 3 ≤ (T.val ∪ U.val).card := by
    by_contra! hsmall
    have hSubT : T.val ⊆ T.val ∪ U.val := Finset.subset_union_left
    have hSubU : U.val ⊆ T.val ∪ U.val := Finset.subset_union_right
    have hTCard := T.property
    have hUCard := U.property
    have hEqT := Finset.eq_of_subset_of_card_le hSubT (by omega)
    have hEqU := Finset.eq_of_subset_of_card_le hSubU (by omega)
    exact hNe (Subtype.ext (hEqT.trans hEqU.symm))
  obtain ⟨V, hV, hsize⟩ := Finset.exists_subset_card_eq hCard
  apply hSimple.2.2 V (by simpa using hsize)
  refine ⟨crossingPoint hSimple T, fun i hi => ?_⟩
  rcases Finset.mem_union.mp (hV hi) with hT | hU
  · exact crossingPoint_on_lines hSimple T i hT
  · rw [h]
    exact crossingPoint_on_lines hSimple U i hU

/-- The sweep can put any prescribed unbounded sector above the
arrangement while assigning distinct horizontal coordinates to all
its crossings. -/
theorem exists_projection_separating_crossings {n : ℕ} (hn : 0 < n)
    {a : Forms605 2 n} {b : Fin n → ℝ} {s : Fin n → Bool}
    (hSimple : simple605 a b) (hu : ¬ bounded605 (region605 a b s)) :
    ∃ (d : E605 2) (horizontal : E605 2 →ₗ[ℝ] ℝ),
      (∀ i, 0 < signedNormal a s i d) ∧ horizontal ≠ 0 ∧ horizontal d = 0 ∧
        Function.Injective (horizontal ∘ crossingPoint hSimple) :=
  exists_sweep_projection hn hSimple hu _ (crossingPoint_injective hSimple)

/-- Coordinates for the prescribed sweep. In this frame every
line has a finite slope and distinct crossings get different abscissas. -/
theorem exists_sweep_frame {n : ℕ} (hn : 0 < n)
    {a : Forms605 2 n} {b : Fin n → ℝ} {s : Fin n → Bool}
    (hSimple : simple605 a b) (hu : ¬ bounded605 (region605 a b s)) :
    ∃ (d e : E605 2) (horizontal vertical : E605 2 →ₗ[ℝ] ℝ),
      (∀ i, 0 < signedNormal a s i d) ∧
      (∀ i, a i d ≠ 0) ∧ horizontal d = 0 ∧ horizontal e = 1 ∧
      (∀ p, p = horizontal p • e + vertical p • d) ∧
      Function.Injective (horizontal ∘ crossingPoint hSimple) := by
  obtain ⟨d, hd, hInj⟩ := exists_transverse_projection hSimple hu _ (crossingPoint_injective hSimple)
  let l := transverse d
  have hL : l ≠ 0 := transverse_ne_zero (direction_ne_zero hn hd)
  have hEval : ∃ e : E605 2, l e ≠ 0 := by
    by_contra! h
    exact hL (LinearMap.ext fun e => by simpa using h e)
  obtain ⟨u, hu⟩ := hEval
  let e : E605 2 := (l u)⁻¹ • u
  have he : l e = 1 := by
    simp [e, smul_eq_mul, inv_mul_cancel₀ hu]
  have hld : l d = 0 := by
    change transverse d d = 0
    rw [transverse_apply, mul_comm (d 0), sub_self]
  refine ⟨d, e, l, -transverse e, hd, fun i hz => (hd i).ne' ((normal_eq_zero_iff a s i d).mpr hz),
    hld, he, ?_, hInj⟩
  intro p
  have hDet : d 0 * e 1 - d 1 * e 0 = 1 := by simpa [l, transverse_apply] using he
  funext i
  fin_cases i
  · change p 0 = transverse d p * e 0 + (-transverse e p) * d 0
    simp only [transverse_apply]
    linear_combination -(p 0) * hDet
  · change p 1 = transverse d p * e 1 + (-transverse e p) * d 1
    simp only [transverse_apply]
    linear_combination -(p 1) * hDet

def flipSign {n : ℕ} (s : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update s i (!(s i))

theorem sweep_slopes_injective {n : ℕ} {a : Forms605 2 n} {b : Fin n → ℝ}
    (hSimple : simple605 a b) (e d : E605 2) (h : E605 2 →ₗ[ℝ] ℝ)
    (heX : h e = 1) (hdX : h d = 0) (hDir : ∀ i, a i d ≠ 0) :
    Function.Injective (fun i => -(a i e) / a i d) := by
  let slope (i : Fin n) := -(a i e) / a i d
  have hSlopeEq (i : Fin n) : slope i * a i d = -(a i e) :=
    div_mul_cancel₀ _ (hDir i)
  intro i j hEq
  change slope i = slope j at hEq
  by_contra hij
  let u : E605 2 := e + slope i • d
  have hUi : a i u = 0 := by simp [u, smul_eq_mul, hSlopeEq i]
  have hUj : a j u = 0 := by simp [u, smul_eq_mul, hEq, hSlopeEq j]
  have hz := zero_of_two_kernels hSimple hij hUi hUj
  have hOne : h u = 1 := by simp [u, smul_eq_mul, heX, hdX]
  simp [hz] at hOne

private theorem signedNormal_flipped {n : ℕ} (a : Forms605 2 n) (s : Fin n → Bool)
    (i : Fin n) : signedNormal a (flipSign s i) i = -signedNormal a s i := by
  cases h : s i <;> simp [signedNormal, flipSign, h]

theorem signedNormal_same {n : ℕ} (a : Forms605 2 n) (s : Fin n → Bool)
    {i j : Fin n} (h : j ≠ i) : signedNormal a (flipSign s i) j = signedNormal a s j := by
  simp [signedNormal, flipSign, Function.update_of_ne h]

/-- A nonempty bounded section on the separating line cannot have
unbounded regions on both sides. The section and the regions use the
closed-half-space and coordinate boundedness predicates of the target. -/
theorem bounded_section_has_bounded_side {n : ℕ} (hn : 2 ≤ n) {a : Forms605 2 n}
    {b : Fin n → ℝ} {s : Fin n → Bool} (hSimple : simple605 a b) (i : Fin n)
    (hPoint : ∃ p ∈ region605 a b s, a i p = b i)
    (hSection : bounded605 {p ∈ region605 a b s | a i p = b i}) :
    bounded605 (region605 a b s) ∨ bounded605 (region605 a b (flipSign s i)) := by
  by_contra! h
  obtain ⟨v, hv⟩ := strict_direction_of_unbounded hSimple h.1
  obtain ⟨w, hw⟩ := strict_direction_of_unbounded hSimple h.2
  obtain ⟨p, hp, hpLine⟩ := hPoint
  let f := signedNormal a s i
  let d := (-(f w)) • v + (f v) • w
  have hFactorV : 0 < -(f w) := by
    simpa [signedNormal_flipped a s i, f] using hw i
  have hFactorW : 0 < f v := hv i
  have hZero : f d = 0 := by
    simp [d, smul_eq_mul]
    ring
  have hParallel : a i d = 0 := (normal_eq_zero_iff a s i d).mp hZero
  have hAway (j : Fin n) (hj : j ≠ i) : 0 < signedNormal a s j d := by
    have hwj := hw j
    rw [signedNormal_same a s hj] at hwj
    simpa only [d, map_add, map_smul, smul_eq_mul] using
      add_pos (mul_pos hFactorV (hv j)) (mul_pos hFactorW hwj)
  have hExists : ∃ j : Fin n, j ≠ i := by
    let u : Fin n := ⟨0, by omega⟩
    let v : Fin n := ⟨1, by omega⟩
    by_cases hEq : i = u
    · refine ⟨v, ?_⟩
      intro he
      have hIndex := congrArg Fin.val (he.trans hEq)
      simp [v, u] at hIndex
    · exact ⟨u, Ne.symm hEq⟩
  obtain ⟨j, hj⟩ := hExists
  have hd : d ≠ 0 := by
    intro he
    simpa [he] using hAway j hj
  apply unbounded_of_ray hd (p := p) _ hSection
  intro t ht
  constructor
  · apply (mem_region_iff a b s _).mpr
    intro k
    have hBase := (mem_region_iff a b s p).mp hp k
    rw [map_add, map_smul, smul_eq_mul]
    have hCoef : 0 ≤ signedNormal a s k d := by
      by_cases he : k = i
      · subst k
        exact le_of_eq hZero.symm
      · exact (hAway k he).le
    linarith [mul_nonneg ht hCoef]
  · simp [map_add, map_smul, hpLine, hParallel]

end SweepDirections
