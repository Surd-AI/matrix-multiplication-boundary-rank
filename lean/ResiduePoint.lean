import CommonPivot

/-! A point quotient with termwise good reduction gives a rational length bound.
    Surd AI; GPT-6.2 Astra developed the proof and its coefficient formulation. -/
namespace Rank22.ResiduePoint

open Rank22 Rank22.CommonPivot
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def target {K : Type*} [Semiring K] (i j k : C) : K :=
  mmEntry K i.1 i.2 j.1 j.2 k.1 k.2

def project {K : Type*} [Ring K] (u : C → K) (p : C) (t : Atom K) : Atom K :=
  atom (fun i => t.left i.1 i.2 - u i * t.left p.1 p.2)
    (fun j => t.middle j.1 j.2) (fun k => t.right k.1 k.2)

theorem val_project {K : Type*} [CommRing K] (u : C → K) (p : C)
    (t : Atom K) (i j k : C) :
    val (project u p t) i j k = val t i j k - u i * val t p j k := by
  simp only [project, atom, val]
  ring

/-- The rank of ordinary binary matrix multiplication modulo any one-dimensional
    first-factor subspace is at least 21 (Tomar §3 and Rudich–Rousseau). -/
def BinaryPoint21 : Prop := ∀ (n : ℕ) (u : C → ZMod 2) (p : C), u p = 1 →
  ∀ (s : Fin n → Atom (ZMod 2)),
  (∀ i j k, (∑ l, val (s l) i j k) = target i j k - u i * target p j k) → 21 ≤ n

def restore (u : C → ZMod 2) (p : C) (s : Fin 3) : Atom (ZMod 2) :=
  atom u (fun j => if p.2 = j.1 ∧ j.2 = s then 1 else 0)
    (fun k => if s = k.1 ∧ p.1 = k.2 then 1 else 0)

theorem complete {n : ℕ} (u : C → ZMod 2) (p : C) (s : Fin n → Atom (ZMod 2))
    (h : ∀ i j k, (∑ l, val (s l) i j k) = target i j k - u i * target p j k) :
    Decomposition (Fin.addCases s (restore u p)) := by
  have restored (i j k : C) :
      (∑ v, val (restore u p v) i j k) = u i * target p j k := by
    rw [Finset.sum_eq_single j.2]
    · by_cases a : p.2 = j.1 <;> by_cases b : j.2 = k.1 <;> by_cases c : p.1 = k.2 <;>
        simp [restore, val, atom, target, mmEntry, a, b, c]
    · intro v _ ne
      simp [restore, val, atom, Ne.symm ne]
    · simp
  intro i j j' k k' i'
  change (∑ l, val (Fin.addCases s (restore u p) l) (i,j) (j',k) (k',i')) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, h, restored, sub_add_cancel, target]

theorem rational_point_good_reduction {n : ℕ} (low : BinaryPoint21)
    (terms : Fin n → Atom ℚ) (pivot : Atom ℚ) (p : C) (u : C → Z₂) (unit : u p = 1)
    (exactness : ∀ i j k, (∑ l, val (terms l) i j k) + val pivot i j k = target i j k)
    (vanish : ∀ i j k, rationalInclusion (val pivot i j k) =
      padicInclusion (u i) * rationalInclusion (val pivot p j k))
    (good : ∀ l i j k, ‖rationalInclusion (val (terms l) i j k) -
      padicInclusion (u i) * rationalInclusion (val (terms l) p j k)‖ ≤ 1) :
    22 ≤ n+1 := by
  classical
  let projected (l : Fin n) := project (fun i => padicInclusion (u i)) p
    (atomMap rationalInclusion (terms l))
  have valp (l : Fin n) (i j k : C) : val (projected l) i j k =
      rationalInclusion (val (terms l) i j k) -
      padicInclusion (u i) * rationalInclusion (val (terms l) p j k) := by
    unfold projected
    rw [val_project]
    simp [val, atomMap]
  choose z hz using fun l => integral_atom (projected l)
    (fun i j k => (valp l i j k) ▸ good l i j k)
  have integral (i j k : C) :
      (∑ l, val (z l) i j k) = (target i j k : Z₂) - u i * target p j k := by
    apply padicInclusion_injective
    simp only [map_sum, hz, valp, map_sub, map_mul, target, map_mmEntry,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hi := congrArg rationalInclusion (exactness i j k)
    have hp := congrArg rationalInclusion (exactness p j k)
    simp only [map_add, map_sum, target, map_mmEntry] at hi hp
    linear_combination hi - padicInclusion (u i) * hp - vanish i j k
  have b := low n (fun i => padicResidue (u i)) p (by simp [unit])
    (fun l => atomMap padicResidue (z l)) (by
      intro i j k
      have h := congrArg padicResidue (integral i j k)
      simpa [val, atomMap, target, map_mmEntry] using h)
  omega

#print axioms rational_point_good_reduction
end
end Rank22.ResiduePoint
