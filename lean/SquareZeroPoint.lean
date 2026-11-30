import ResiduePoint

/-! The first-slot point quotient of the square-zero three-dimensional multiplication tensor. -/

namespace Rank22.SquareZeroPoint

open Rank22 Rank22.CommonPivot Rank22.ResiduePoint

/-- The multiplication tensor of the algebra on `1,x,y` with `(x,y)² = 0`,
after arbitrary factor embeddings given by three coordinate families. -/
def squareZeroEntry {K : Type*} [Semiring K] (a b c : Fin 3 → C → K) (i j k : C) : K :=
  a 0 i * b 0 j * c 0 k + a 0 i * b 1 j * c 1 k + a 1 i * b 0 j * c 1 k +
    a 0 i * b 2 j * c 2 k + a 2 i * b 0 j * c 2 k

/-- The two surviving pure tensors after killing the first input's unit covector `a 0`. -/
def quotientAtoms {K : Type*} [Ring K] (a b c : Fin 3 → C → K) (p : C) (s : Fin 2) : Atom K :=
  atom (fun i ↦ a s.succ i - a 0 i * a s.succ p) (b 0) (c s.succ)

theorem quotient_entry {K : Type*} [CommRing K] (a b c : Fin 3 → C → K) (p : C)
    (hp : a 0 p = 1) (i j k : C) :
    (∑ s, val (quotientAtoms a b c p s) i j k) =
      squareZeroEntry a b c i j k - a 0 i * squareZeroEntry a b c p j k := by
  simp [Fin.sum_univ_two, quotientAtoms, squareZeroEntry, val, atom, hp]
  ring

/-- With the binary point-quotient lower bound as hypothesis, an embedded square-zero
block needs at least nineteen other binary pure summands in matrix multiplication. -/
theorem at_least_nineteen_ordinary {n : ℕ} (low : BinaryPoint21)
    (terms : Fin n → Atom (ZMod 2)) (a b c : Fin 3 → C → ZMod 2) (p : C)
    (hp : a 0 p = 1)
    (h : ∀ i j k, (∑ s, val (terms s) i j k) + squareZeroEntry a b c i j k = target i j k) :
    19 ≤ n := by
  let ordinary (s : Fin n) := project (a 0) p (terms s)
  let all := Fin.append ordinary (quotientAtoms a b c p)
  have hlen := low (n + 2) (a 0) p hp all (by
    intro i j k
    simp only [all, Fin.sum_univ_add, Fin.append_left, Fin.append_right, ordinary, val_project,
      quotient_entry a b c p hp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linear_combination h i j k - a 0 i * h p j k)
  omega

#print axioms Rank22.SquareZeroPoint.quotient_entry
#print axioms Rank22.SquareZeroPoint.at_least_nineteen_ordinary

end Rank22.SquareZeroPoint
