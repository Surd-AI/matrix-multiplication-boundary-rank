import SplitSquareProjection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! Lean certificate interface for the two active observation blocks.
Surd AI. GPT-6.2 Astra formalized the raw square and separation checks. -/

namespace Rank22.SplitTwoActiveCertificates

open Rank22.SplitSquareData Rank22.SplitSquareProjection
open scoped BigOperators

abbrev Row9 := Fin 9 → ℤ
abbrev Row45 := Fin 45 → ℤ
abbrev Equations := Fin 10 → Row9

def evaluate {n : ℕ} (r : Fin n → ℤ) : (Fin n → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ∑ i, (r i : ℚ) * x i
  map_add' x y := by simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem eval_add_rows {n : ℕ} (a b : Fin n → ℤ) (x : Fin n → ℚ) :
    evaluate (a+b) x = evaluate a x + evaluate b x := by
  simp [evaluate, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem eval_scale_rows {n : ℕ} (c : ℤ) (a : Fin n → ℤ) (x : Fin n → ℚ) :
    evaluate (c • a) x = (c : ℚ) * evaluate a x := by
  simp only [evaluate, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, zsmul_eq_mul,
    Int.cast_id, Int.cast_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

def pairIndices : Fin 45 → Fin 9 × Fin 9 :=
  ![(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),
    (1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),
    (2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),
    (3,3),(3,4),(3,5),(3,6),(3,7),(3,8),
    (4,4),(4,5),(4,6),(4,7),(4,8),(5,5),(5,6),(5,7),(5,8),
    (6,6),(6,7),(6,8),(7,7),(7,8),(8,8)]

def productCoeffs (a b : Row9) (k : Fin 45) : ℤ :=
  let (i, j) := pairIndices k
  a i * b j + if i = j then 0 else a j * b i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem evaluate_productCoeffs (a b : Row9) (x : Input) :
    evaluate (productCoeffs a b) (squareCoords x) = evaluate a x * evaluate b x := by
  simp [evaluate, productCoeffs, pairIndices, squareCoords, Fin.sum_univ_succ]
  ring

def linearCombination (E : Equations) (terms : List (Fin 10 × ℤ)) : Row9 :=
  (terms.map fun (k, c) ↦ c • E k).sum

def quadraticCombination (E : Equations) (terms : List (Fin 10 × Row9)) : Row45 :=
  (terms.map fun (k, g) ↦ productCoeffs (E k) g).sum

theorem evaluate_linearCombination_zero (E : Equations) (terms : List (Fin 10 × ℤ)) (x : Input)
    (hx : ∀ k, evaluate (E k) x = 0) : evaluate (linearCombination E terms) x = 0 := by
  induction terms with
  | nil => simp [linearCombination, evaluate]
  | cons term terms ih =>
    rcases term with ⟨k, c⟩
    simp only [linearCombination, List.map_cons, List.sum_cons]
    rw [eval_add_rows, eval_scale_rows, hx, mul_zero, zero_add]
    exact ih

theorem evaluate_quadraticCombination_zero (E : Equations) (terms : List (Fin 10 × Row9))
    (x : Input) (hx : ∀ k, evaluate (E k) x = 0) :
    evaluate (quadraticCombination E terms) (squareCoords x) = 0 := by
  induction terms with
  | nil => simp [quadraticCombination, evaluate]
  | cons term terms ih =>
    rcases term with ⟨k, g⟩
    simp only [quadraticCombination, List.map_cons, List.sum_cons]
    rw [eval_add_rows, evaluate_productCoeffs, hx, zero_mul, zero_add]
    exact ih

theorem zero_of_linear_certificate (E : Equations) (terms : List (Fin 10 × ℤ))
    (r : Row9) (scale : ℤ) (hs : scale ≠ 0) (identity : linearCombination E terms = scale • r)
    (x : Input) (hx : ∀ k, evaluate (E k) x = 0) : evaluate r x = 0 := by
  have h := evaluate_linearCombination_zero E terms x hx
  rw [identity, eval_scale_rows] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hs)

theorem zero_of_quadratic_certificate (E : Equations) (terms : List (Fin 10 × Row9))
    (r : Row45) (identity : quadraticCombination E terms = r)
    (x : Input) (hx : ∀ k, evaluate (E k) x = 0) : evaluate r (squareCoords x) = 0 := by
  rw [← identity]
  exact evaluate_quadraticCombination_zero E terms x hx

theorem no_cover_of_raw_separator (r : Row45) (j : Fin 6)
    (plane_zero : ∀ k, evaluate r (planeForm k) = 0)
    (target_nonzero : evaluate r (targetRaw j) ≠ 0)
    {m : ℕ} (x : Fin m → Input) (squares_zero : ∀ k, evaluate r (squareCoords (x k)) = 0) :
    ¬ targetRaw j ∈ planeSpan ⊔ Submodule.span ℚ (Set.range fun k ↦ squareCoords (x k)) := by
  have hp : planeSpan ≤ LinearMap.ker (evaluate r) := by
    rw [planeSpan, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact plane_zero k
  have hs : Submodule.span ℚ (Set.range fun k ↦ squareCoords (x k)) ≤
      LinearMap.ker (evaluate r) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact squares_zero k
  intro h
  exact target_nonzero (sup_le hp hs h)

end Rank22.SplitTwoActiveCertificates

#print axioms Rank22.SplitTwoActiveCertificates.evaluate_productCoeffs
#print axioms Rank22.SplitTwoActiveCertificates.zero_of_linear_certificate
#print axioms Rank22.SplitTwoActiveCertificates.zero_of_quadratic_certificate
#print axioms Rank22.SplitTwoActiveCertificates.no_cover_of_raw_separator
