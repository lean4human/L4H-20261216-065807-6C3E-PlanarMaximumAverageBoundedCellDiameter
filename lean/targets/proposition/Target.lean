import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.Order.Lattice.Nat

abbrev E605 (d : ℕ) := Fin d → ℝ
abbrev Forms605 (d n : ℕ) := Fin n → (E605 d →ₗ[ℝ] ℝ)

def simple605 {d n : ℕ} (a : Forms605 d n) (b : Fin n → ℝ) : Prop :=
  (∀ i, a i ≠ 0) ∧
  (∀ T : Finset (Fin n), T.card = d → ∃! x : E605 d, ∀ i ∈ T, a i x = b i) ∧
  (∀ T : Finset (Fin n), T.card = d+1 → ¬ ∃ x : E605 d, ∀ i ∈ T, a i x = b i)

def region605 {d n : ℕ} (a : Forms605 d n) (b : Fin n → ℝ)
    (s : Fin n → Bool) : Set (E605 d) :=
  {x | ∀ i, if s i then a i x ≤ b i else b i ≤ a i x}

def bounded605 {d : ℕ} (P : Set (E605 d)) : Prop :=
  ∃ r : ℝ, ∀ x ∈ P, ∀ j, |x j| ≤ r

noncomputable def cells605 {d n : ℕ} (a : Forms605 d n) (b : Fin n → ℝ) :
    Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter fun s =>
    (∃ x : E605 d, ∀ i, if s i then a i x < b i else b i < a i x) ∧
    bounded605 (region605 a b s)

def vertex605 {d : ℕ} (P : Set (E605 d)) (x : E605 d) : Prop :=
  x ∈ P ∧ ∀ y ∈ P, ∀ z ∈ P, x + x = y + z → y = z

def edge605 {d : ℕ} (P : Set (E605 d)) (x y : E605 d) : Prop :=
  x ≠ y ∧ ∃ L : E605 d →ₗ[ℝ] ℝ, L y = L x ∧
    (∀ z ∈ P, L z ≤ L x) ∧
    ∀ z ∈ P, L z = L x → ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (1 - t) • x + t • y

noncomputable def diam605 {d : ℕ} (P : Set (E605 d)) : ℕ :=
  sInf {k : ℕ | ∀ x y, vertex605 P x → vertex605 P y →
    ∃ r : ℕ, r ≤ k ∧ ∃ w : ℕ → E605 d, w 0 = x ∧ w r = y ∧
      (∀ j ≤ r, vertex605 P (w j)) ∧ ∀ j < r, edge605 P (w j) (w (j+1))}

noncomputable def avg605 {d n : ℕ} (a : Forms605 d n) (b : Fin n → ℝ) : ℝ :=
  (∑ s ∈ cells605 a b, (diam605 (region605 a b s) : ℝ)) / (cells605 a b).card

def maximum605 (d n : ℕ) (u : ℝ) : Prop :=
  (∀ (a : Forms605 d n) (b : Fin n → ℝ), simple605 a b → avg605 a b ≤ u) ∧
  ∃ (a : Forms605 d n) (b : Fin n → ℝ), simple605 a b ∧ avg605 a b = u

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 4 ≤ n → maximum605 2 n
    (2 - 2 * (((n+1)/2 : ℕ) : ℝ) / (((n : ℝ)-1)*(n-2)))