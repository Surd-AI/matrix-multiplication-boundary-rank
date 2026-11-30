import ReflectionSkew
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Seven split-inner wedges for the three antisymmetric outputs

Surd AI. GPT-6.2 Astra constructed the split inner form and formalized its
ordinary-coordinate coefficient identity.
-/

namespace Rank22.SplitInnerSkew

structure Wedge where
  u : Fin 9 → ℤ
  v : Fin 9 → ℤ
  weight : Fin 3 → ℤ

def bank : List Wedge := [
  ⟨![0,1,0,1,0,0,0,0,0], ![0,-1,0,0,0,0,1,-1,1], ![1,0,0]⟩,
  ⟨![0,0,1,1,-1,1,0,0,0], ![0,0,-1,0,0,0,1,0,0], ![0,1,0]⟩,
  ⟨![0,0,0,1,-1,0,0,0,0], ![0,0,0,0,0,0,1,0,1], ![-1,-1,0]⟩,
  ⟨![-1,1,-1,0,0,0,0,1,0], ![0,0,0,0,0,1,0,1,0], ![0,0,-1]⟩,
  ⟨![-1,1,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,-1,1], ![-1,0,-1]⟩,
  ⟨![1,0,1,0,0,0,0,0,0], ![0,0,0,0,1,-1,0,0,0], ![0,1,1]⟩,
  ⟨![1,0,0,0,1,0,0,0,0], ![-1,0,0,0,0,0,0,0,1], ![-1,-1,-1]⟩]

def innerChannel (c a : Fin 3) : Fin 9 := ⟨3 * c.val + a.val, by omega⟩

def physicalIndex (j : Fin 9) : Fin 3 := ⟨j.val % 3, by omega⟩

/-- Twice the right-factor conversion induced by `J⁻¹ = I - 11ᵀ/2`. -/
def twiceRightStandard (x : Fin 9 → ℤ) (j : Fin 9) : ℤ :=
  let a := physicalIndex j
  2 * x j - (x (innerChannel 0 a) + x (innerChannel 1 a) + x (innerChannel 2 a))

def rightStandard (x : Fin 9 → ℤ) (j : Fin 9) : ℚ := (twiceRightStandard x j : ℚ) / 2

structure DoubledProduct where
  left : Fin 9 → ℤ
  twiceRight : Fin 9 → ℤ
  out : Fin 3 → ℤ

def doubledProducts : List DoubledProduct := bank.flatMap fun e ↦ [
  ⟨e.u, twiceRightStandard e.v, e.weight⟩,
  ⟨e.v, twiceRightStandard e.u, fun k ↦ -e.weight k⟩]

structure Product (K : Type*) where
  left : Fin 9 → K
  right : Fin 9 → K
  out : Fin 3 → K

def DoubledProduct.ordinary (K : Type*) [Field K] (p : DoubledProduct) : Product K :=
  ⟨fun i ↦ p.left i, fun j ↦ (p.twiceRight j : K) / 2, fun k ↦ p.out k⟩

/-- The 14 products in ordinary input coordinates. -/
def ordinaryProducts (K : Type*) [Field K] : List (Product K) :=
  doubledProducts.map (DoubledProduct.ordinary K)

def ordinaryEntry (i j : Fin 9) (k : Fin 3) : ℚ := ReflectionSkew.target i j k

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
/-- Check the coefficients in the integer lattice of doubled products. -/
theorem fourteen_doubled_product_check : doubledProducts.length = 14 ∧
    ∀ (i j : Fin 9) (k : Fin 3),
      (doubledProducts.map fun p ↦ p.left i * p.twiceRight j * p.out k).sum =
        2 * ReflectionSkew.target i j k := by decide

/-- The doubled integral check gives an ordinary 14-product identity over
every field of characteristic different from two. -/
theorem fourteen_ordinary_product_formula_of_two_ne_zero (K : Type*) [Field K]
    (nonzeroTwo : (2 : K) ≠ 0) : (ordinaryProducts K).length = 14 ∧
    ∀ (i j : Fin 9) (k : Fin 3),
      ((ordinaryProducts K).map fun p ↦ p.left i * p.right j * p.out k).sum =
        (ReflectionSkew.target i j k : K) := by
  refine ⟨by simpa [ordinaryProducts] using fourteen_doubled_product_check.1, ?_⟩
  intro i j k
  have h (ps : List DoubledProduct) :
      (ps.map (fun p ↦ (p.ordinary K).left i * (p.ordinary K).right j * (p.ordinary K).out k)).sum =
        (((ps.map (fun p ↦ p.left i * p.twiceRight j * p.out k)).sum : ℤ) : K) / 2 := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      simp only [DoubledProduct.ordinary, Int.cast_add, Int.cast_mul]
      ring
  rw [ordinaryProducts, List.map_map]
  simp only [Function.comp_def]
  rw [h, fourteen_doubled_product_check.2 i j k]
  push_cast
  apply (div_eq_iff nonzeroTwo).2
  ring

/-- In particular, the ordinary rational coefficients agree in all
9 × 9 × 3 input/output positions. -/
theorem fourteen_ordinary_product_formula : (ordinaryProducts ℚ).length = 14 ∧
    ∀ (i j : Fin 9) (k : Fin 3),
      ((ordinaryProducts ℚ).map fun p ↦ p.left i * p.right j * p.out k).sum =
        ordinaryEntry i j k :=
  fourteen_ordinary_product_formula_of_two_ne_zero ℚ (by norm_num)

end Rank22.SplitInnerSkew

#print axioms Rank22.SplitInnerSkew.fourteen_ordinary_product_formula
#print axioms Rank22.SplitInnerSkew.fourteen_ordinary_product_formula_of_two_ne_zero
