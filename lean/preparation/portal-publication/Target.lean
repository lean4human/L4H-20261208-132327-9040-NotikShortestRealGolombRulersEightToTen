import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Operations
import Mathlib.Order.Fin.Basic

/-- A normalized real 1-separated ruler with k + 1 marks. -/
def notikRealRuler {k : ℕ} (x : Fin (k + 1) → ℝ) : Prop :=
  x 0 = 0 ∧
    (∀ i j, i < j → 1 ≤ x j - x i) ∧
    (∀ i j a b, i < j → a < b → (i, j) ≠ (a, b) →
      1 ≤ |(x j - x i) - (x b - x a)|)

/-- A normalized integer Golomb ruler with k + 1 marks. -/
def notikIntegerRuler {k : ℕ} (z : Fin (k + 1) → ℤ) : Prop :=
  z 0 = 0 ∧ StrictMono z ∧
    (∀ i j a b, i < j → a < b → (i, j) ≠ (a, b) →
      z j - z i ≠ z b - z a)

/-- For normalized rulers, the last mark is the length. -/
def notikRealMinimizers (k : ℕ) : Set (Fin (k + 1) → ℝ) :=
  {x | notikRealRuler x ∧
    ∀ y, notikRealRuler y → x (Fin.last k) ≤ y (Fin.last k)}

def notikIntegerMinimizers (k : ℕ) : Set (Fin (k + 1) → ℤ) :=
  {z | notikIntegerRuler z ∧
    ∀ w, notikIntegerRuler w → z (Fin.last k) ≤ w (Fin.last k)}

def notikCastMarks {k : ℕ} (z : Fin (k + 1) → ℤ) : Fin (k + 1) → ℝ :=
  fun i => (z i : ℝ)

/-- Notik, arXiv:2611.22656v1, Section 10, third bullet, p. 8. -/
def wishpool_target_prop : Prop :=
  notikRealMinimizers 7 = notikCastMarks '' notikIntegerMinimizers 7 ∧
  notikRealMinimizers 8 = notikCastMarks '' notikIntegerMinimizers 8 ∧
  notikRealMinimizers 9 = notikCastMarks '' notikIntegerMinimizers 9
