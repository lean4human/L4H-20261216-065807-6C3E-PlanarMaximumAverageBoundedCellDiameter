import TriangleClearTriples
import SweepLeftCount

namespace TriangleCrossingForms

open SweepDirections SweepExposedSegment

/-- No line outside the triple meets an open side between two of its crossings. -/
def ClearTriangle {n : ℕ} (a : Forms605 2 n) (b : Fin n → ℝ) (T : Triple n) : Prop :=
  ∀ ⦃i j k : Fin n⦄ (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k),
    triple hij hik hjk = T →
    ∀ ⦃p q : E605 2⦄, a i p = b i → a j p = b j → a i q = b i → a k q = b k →
    ∀ l ∉ T.val, ∀ t : ℝ, 0 < t → t < 1 → a l (interpolate p q t) ≠ b l

/-- A frozen simple arrangement admits at least n−2 triples with all
three open sides clear of the other lines. -/
theorem clear_triangles_ncard_ge {g : ℕ} {a : Forms605 2 (g + 2)} {b : Fin (g + 2) → ℝ}
    (hSimple : simple605 a b) : g ≤ {T : Triple (g + 2) | ClearTriangle a b T}.ncard := by
  classical
  obtain ⟨s, hs⟩ := SweepLeftCount.exists_unbounded_region a b
  obtain ⟨d, e, h, v, _, hDir, hd, he, hFrame, _⟩ :=
    exists_sweep_frame (by omega) hSimple hs
  let slope (i : Fin (g + 2)) := -(a i e) / a i d
  let offset (i : Fin (g + 2)) := b i / a i d
  have hSlope : Function.Injective slope := sweep_slopes_injective hSimple e d h he hd hDir
  have hGraph (i : Fin (g + 2)) (x y : ℝ) :
      a i (x • e + y • d) = b i ↔ y = slope i * x + offset i := by
    have hHeight : slope i * x + offset i = (b i - x * a i e) / a i d := by
      dsimp [slope, offset]
      field_simp [hDir i]
      ring
    rw [hHeight, eq_div_iff (hDir i)]
    simp only [map_add, map_smul, smul_eq_mul]
    constructor <;> intro hz <;> linarith
  have hX {i j : Fin (g + 2)} (hij : i ≠ j) {p : E605 2}
      (hi : a i p = b i) (hj : a j p = b j) : crossing slope i j offset = h p := by
    apply (crossing_eq_iff slope offset (fun eq => hij (hSlope eq)) _).mpr
    have hpi := (hGraph i (h p) (v p)).mp ((hFrame p) ▸ hi)
    have hpj := (hGraph j (h p) (v p)).mp ((hFrame p) ▸ hj)
    exact hpi.symm.trans hpj
  have hNonconcurrent : NoTripleCrossing slope offset := by
    intro i j k hij hik hjk hz
    have hCross : crossing slope i j offset = crossing slope i k offset := sub_eq_zero.mp hz
    let x := crossing slope i j offset
    let y := slope i * x + offset i
    have hj : y = slope j * x + offset j :=
      (crossing_eq_iff slope offset (fun eq => hij (hSlope eq)) x).mp rfl
    have hk : y = slope k * x + offset k :=
      (crossing_eq_iff slope offset (fun eq => hik (hSlope eq)) x).mp hCross.symm
    let T := triple hij hik hjk
    apply hSimple.2.2 T.val (by simpa using T.property)
    refine ⟨x • e + y • d, fun l hl => ?_⟩
    change l ∈ ({i, j, k} : Finset (Fin (g + 2))) at hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact (hGraph _ _ _).mpr rfl
    · exact (hGraph _ _ _).mpr hj
    · exact (hGraph _ _ _).mpr hk
  refine (sideClear_triples_ncard_ge hSlope hNonconcurrent).trans (Set.ncard_mono ?_)
  intro T hClear
  change SideClear slope offset T at hClear
  change ClearTriangle a b T
  intro i j k hij hik hjk hT p q hpI hpJ hqI hqK l hl t ht0 ht1 hHit
  have hli : i ≠ l := by
    intro heq
    apply hl
    rw [← hT, ← heq]
    simp [triple]
  have hpX := hX hij hpI hpJ
  have hqX := hX hik hqI hqK
  have hNe : h p ≠ h q := by
    intro hEq
    exact hNonconcurrent hij hik hjk (sub_eq_zero.mpr (hpX.trans (hEq.trans hqX.symm)))
  have hSideI : a i (interpolate p q t) = b i := by
    rw [map_interpolate, hpI, hqI]
    ring
  have hHitX := hX hli hSideI hHit
  rw [map_interpolate] at hHitX
  apply hClear hij hik hjk hT l hl
  rw [hpX, hqX, hHitX]
  rcases lt_or_gt_of_ne hNe with hLt | hGt
  · left
    constructor
    · nlinarith [mul_pos ht0 (sub_pos.mpr hLt)]
    · nlinarith [mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hLt)]
  · right
    constructor
    · nlinarith [mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hGt)]
    · nlinarith [mul_pos ht0 (sub_pos.mpr hGt)]

end TriangleCrossingForms
