import TwoPole
import Mathlib.Data.Fin.VecNotation

/-! The first seven-dimensional Ballard core and its integral reconstruction. -/

namespace Rank22.SevenCore

structure Factors (d : ℕ) (R : Type*) where
  left : Fin d → R
  middle : Fin d → R
  right : Fin d → R

def Factors.map {d : ℕ} {R S : Type*} (f : R → S) (a : Factors d R) : Factors d S :=
  ⟨f ∘ a.left, f ∘ a.middle, f ∘ a.right⟩

def coordinate {d : ℕ} {R : Type*} [Mul R] (a : Factors d R) (x y z : Fin d) : R :=
  a.left x * a.middle y * a.right z

def coefficients {d n : ℕ} {R : Type*} [Semiring R]
    (a : Fin n → Factors d R) (x y z : Fin d) : R :=
  ∑ t, coordinate (a t) x y z

private def flatIndex (i j : Fin 3) : Fin 9 := ⟨3 * i.val + j.val, by omega⟩

private def unflatten {R : Type*} (a : Factors 9 R) : Atom R :=
  ⟨fun i j => a.left (flatIndex i j), fun i j => a.middle (flatIndex i j),
    fun i j => a.right (flatIndex i j)⟩

private def liftVector {R : Type*} [Semiring R] (w : Fin 7 → Fin 9 → R)
    (v : Fin 7 → R) (i : Fin 9) : R := ∑ x, v x * w x i

def liftAtom {R : Type*} [Semiring R] (w : Fin 7 → Fin 9 → R) (a : Factors 7 R) : Atom R :=
  unflatten ⟨liftVector w a.left, liftVector w a.middle, liftVector w a.right⟩

private def contraction {R : Type*} [Semiring R] (w : Fin 7 → Fin 9 → R)
    (T : Fin 7 → Fin 7 → Fin 7 → R) (i j k : Fin 9) : R :=
  ∑ x, ∑ y, ∑ z, (w x i * w y j * w z k) * T x y z

private theorem lift_entry {R : Type*} [CommSemiring R] (w : Fin 7 → Fin 9 → R)
    (a : Factors 7 R) (i j j' k k' i' : Fin 3) :
    entry (liftAtom w a) i j j' k k' i' =
      contraction w (coordinate a) (flatIndex i j) (flatIndex j' k) (flatIndex k' i') := by
  simp only [liftAtom, unflatten, entry, liftVector, contraction, coordinate]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  ring

private theorem sum_lift_entry {R : Type*} [CommSemiring R] {n : ℕ} (w : Fin 7 → Fin 9 → R)
    (a : Fin n → Factors 7 R) (i j j' k k' i' : Fin 3) :
    (∑ s, entry (liftAtom w (a s)) i j j' k k' i') =
      contraction w (coefficients a) (flatIndex i j) (flatIndex j' k) (flatIndex k' i') := by
  simp only [lift_entry, contraction, coefficients, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]

theorem lift_congr {R : Type*} [CommSemiring R] {m n : ℕ} (w : Fin 7 → Fin 9 → R)
    (a : Fin m → Factors 7 R) (b : Fin n → Factors 7 R)
    (h : ∀ x y z, coefficients a x y z = coefficients b x y z) (i j j' k k' i' : Fin 3) :
    (∑ s, entry (liftAtom w (a s)) i j j' k k' i') =
      ∑ s, entry (liftAtom w (b s)) i j j' k k' i' := by
  rw [sum_lift_entry, sum_lift_entry, funext fun x => funext fun y => funext (h x y)]

private theorem map_lift {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (w : Fin 7 → Fin 9 → R) (a : Factors 7 R) :
    atomMap f (liftAtom w a) = liftAtom (fun x i => f (w x i)) (a.map f) := by
  simp [atomMap, liftAtom, unflatten, liftVector, Factors.map, map_sum]

private def cube {d : ℕ} (v : Fin d → ℤ) : Factors d ℤ := ⟨v, v, v⟩

private def rotate {d : ℕ} (a : Factors d ℤ) : Factors d ℤ := ⟨a.middle, a.right, a.left⟩

private def coreOrbit : Factors 7 ℤ :=
  ⟨![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, -1, 1], ![0, 0, 0, 1, -1, 0, 1]⟩

/-- `known_12` in orbit 0 of `cyclic-seven-targets.json`, from Ballard et al. (69)–(76). -/
def known : Fin 12 → Factors 7 ℤ := ![
  cube ![0, 1, -1, 0, 1, 0, -1],
  cube ![1, 0, 0, 1, 0, 0, 0],
  cube ![0, 0, -1, 0, 1, -1, 0],
  cube ![0, 0, -1, 1, 0, 0, 0],
  cube ![0, 0, 0, 0, 0, 0, -1],
  cube ![-1, 0, 1, -1, 0, 0, 0],
  cube ![0, 0, 1, 0, -1, 0, 1],
  cube ![0, -1, 0, 0, -1, 0, 1],
  cube ![0, -1, 1, 0, -1, 1, 0],
  coreOrbit, rotate coreOrbit, rotate (rotate coreOrbit)]

private def fixedOrbit1 : Factors 9 ℤ :=
  ⟨![0, 0, 0, 0, 0, 0, -1, 0, 0], ![0, 1, -1, 0, 1, -1, 0, 1, -1],
    ![0, 0, -1, 0, 0, -1, 0, 0, 0]⟩

private def fixedOrbit2 : Factors 9 ℤ :=
  ⟨![-1, 1, 0, -1, 1, 0, -1, 1, 0], ![0, 0, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 1, 0, 0]⟩

private def fixedOrbit3 : Factors 9 ℤ :=
  ⟨![0, 1, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![1, -1, 0, 1, -1, 0, 0, 0, 0]⟩

private def fixedFlat : Fin 11 → Factors 9 ℤ := ![
  cube ![1, 0, 0, 0, 0, 0, 0, 0, 0], cube ![0, 0, 1, 0, 0, 1, 0, 0, 1],
  fixedOrbit1, rotate fixedOrbit1, rotate (rotate fixedOrbit1),
  fixedOrbit2, rotate fixedOrbit2, rotate (rotate fixedOrbit2),
  fixedOrbit3, rotate fixedOrbit3, rotate (rotate fixedOrbit3)]

def fixed (s : Fin 11) : Atom ℤ := unflatten (fixedFlat s)

/-- The core coordinates are original coordinates 1 through 7, indexed from zero. -/
def liftWeight (x : Fin 7) (i : Fin 9) : ℤ :=
  if i.val = x.val + 1 then 1 else if i.val = 8 ∧ 5 ≤ x.val then -1 else 0

def integerFormula : Fin (12 + 11) → Atom ℤ :=
  Fin.addCases (fun s => liftAtom liftWeight (known s)) fixed

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- Checks all 729 integer coefficients using kernel reduction. -/
theorem integer_decomposition : Decomposition integerFormula := by
  unfold Decomposition
  decide +kernel

def rationalKnown (s : Fin 12) : Factors 7 ℚ := (known s).map (Int.castRingHom ℚ)

def rationalFormula {n : ℕ} (a : Fin n → Factors 7 ℚ) : Fin (n + 11) → Atom ℚ :=
  Fin.addCases (fun s => liftAtom (fun x i => (liftWeight x i : ℚ)) (a s))
    (fun s => atomMap (Int.castRingHom ℚ) (fixed s))

/-- Matching the 343 core coefficients suffices to construct all 729 full coefficients. -/
theorem rational_lift {n : ℕ} (a : Fin n → Factors 7 ℚ)
    (h : ∀ x y z, coefficients a x y z = coefficients rationalKnown x y z) :
    Decomposition (rationalFormula a) := by
  intro i j j' k k' i'
  have base := (integer_decomposition.map (Int.castRingHom ℚ)) i j j' k k' i'
  rw [Fin.sum_univ_add] at base ⊢
  simp only [rationalFormula, Fin.addCases_left, Fin.addCases_right]
  simp only [integerFormula, Fin.addCases_left, Fin.addCases_right, map_lift] at base
  rw [lift_congr (fun x i => (liftWeight x i : ℚ)) a rationalKnown h i j j' k k' i']
  exact base

theorem rational22 (a : Fin 11 → Factors 7 ℚ)
    (h : ∀ x y z, coefficients a x y z = coefficients rationalKnown x y z) :
    ∃ b : Fin 22 → Atom ℚ, Decomposition b :=
  ⟨rationalFormula a, rational_lift a h⟩

theorem rational_at_most22 {n : ℕ} (hn : n ≤ 11) (a : Fin n → Factors 7 ℚ)
    (h : ∀ x y z, coefficients a x y z = coefficients rationalKnown x y z) :
    ∃ m ≤ 22, ∃ b : Fin m → Atom ℚ, Decomposition b :=
  ⟨n + 11, by omega, rationalFormula a, rational_lift a h⟩

#print axioms integer_decomposition
#print axioms lift_congr
#print axioms rational_lift
#print axioms rational22
#print axioms rational_at_most22

end Rank22.SevenCore
