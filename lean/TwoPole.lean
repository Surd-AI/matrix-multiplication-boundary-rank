import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Specialization at 2 and a normalized two-pole reduction

The finite-field lower bound has the exact published statement of
`Top.RankGe23` in Tomar's development. It is an explicit hypothesis.
-/

namespace Rank22

abbrev M3 (R : Type*) := Matrix (Fin 3) (Fin 3) R

structure Atom (R : Type*) where
  left : M3 R
  middle : M3 R
  right : M3 R

def entry {R : Type*} [Mul R] (a : Atom R)
    (i j j' k k' i' : Fin 3) : R :=
  a.left i j * a.middle j' k * a.right k' i'

def mmEntry (R : Type*) [Zero R] [One R] (i j j' k k' i' : Fin 3) : R :=
  if j = j' ∧ k = k' ∧ i = i' then 1 else 0

def Decomposition {R : Type*} [Semiring R] {n : ℕ} (a : Fin n → Atom R) : Prop :=
  ∀ i j j' k k' i', ∑ s, entry (a s) i j j' k k' i' = mmEntry R i j j' k k' i'

/-- Same proposition as Tomar's `Top.RankGe23`, with the trace-index convention. -/
def TomarRankGe23 : Prop :=
  ∀ (n : ℕ) (a b c : Fin n → M3 (ZMod 2)),
    (∀ (i j j' k k' i' : Fin 3),
      ∑ s, a s i j * b s j' k * c s k' i' =
        if j = j' ∧ k = k' ∧ i = i' then 1 else 0) → 23 ≤ n

def atomMap {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (a : Atom R) :
    Atom S :=
  ⟨fun i j => f (a.left i j), fun i j => f (a.middle i j), fun i j => f (a.right i j)⟩

@[simp] theorem map_entry {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (a : Atom R) (i j j' k k' i' : Fin 3) :
    f (entry a i j j' k k' i') = entry (atomMap f a) i j j' k k' i' := by
  simp [entry, atomMap]

@[simp] theorem map_mmEntry {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (i j j' k k' i' : Fin 3) :
    f (mmEntry R i j j' k k' i') = mmEntry S i j j' k k' i' := by
  by_cases h : j = j' ∧ k = k' ∧ i = i' <;> simp [mmEntry, h]

theorem Decomposition.map {R S : Type*} [Semiring R] [Semiring S] {n : ℕ}
    {a : Fin n → Atom R} (h : Decomposition a) (f : R →+* S) :
    Decomposition (fun s => atomMap f (a s)) := by
  intro i j j' k k' i'
  simpa only [map_sum, map_entry, map_mmEntry] using
    congrArg f (h i j j' k k' i')

theorem TomarRankGe23.length {n : ℕ} (low : TomarRankGe23)
    (a : Fin n → Atom (ZMod 2)) (h : Decomposition a) : 23 ≤ n := by
  exact low n (fun s => (a s).left) (fun s => (a s).middle) (fun s => (a s).right) h

/-- An entrywise equality to rank-one integral lifts suffices, regardless of
which rational factor gauges were used in the original presentation. -/
theorem lifted_decomposition_ge23 {R K : Type*} [Semiring R] [Semiring K] {n : ℕ}
    (low : TomarRankGe23) (ι : R →+* K) (injective : Function.Injective ι)
    (red : R →+* ZMod 2) (original : Fin n → Atom K) (lifts : Fin n → Atom R)
    (h : Decomposition original)
    (hlift : ∀ s i j j' k k' i',
      ι (entry (lifts s) i j j' k k' i') = entry (original s) i j j' k k' i') :
    23 ≤ n := by
  have hR : Decomposition lifts := by
    intro i j j' k k' i'
    apply injective
    simpa only [map_sum, map_mmEntry, hlift] using h i j j' k k' i'
  exact low.length _ (hR.map red)

/-- Membership in the coefficient subring is an additive condition on the
entire pure tensor. If all other terms are integral, so is the remaining one. -/
theorem remaining_term_integral {K : Type*} [Ring K] {n : ℕ}
    (R : Subring K) (a : Fin n → Atom K) (h : Decomposition a) (bad : Fin n)
    (others : ∀ s, s ≠ bad → ∀ i j j' k k' i', entry (a s) i j j' k k' i' ∈ R) :
    ∀ i j j' k k' i', entry (a bad) i j j' k k' i' ∈ R := by
  intro i j j' k k' i'
  have hrest :
      (∑ s ∈ (Finset.univ : Finset (Fin n)).erase bad, entry (a s) i j j' k k' i') ∈ R := by
    exact R.sum_mem fun s hs => others s (Finset.mem_erase.mp hs).1 i j j' k k' i'
  have htotal : mmEntry K i j j' k k' i' ∈ R := by
    simp only [mmEntry]
    split
    · exact R.one_mem
    · exact R.zero_mem
  have herase := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin n)))
    (f := fun s => entry (a s) i j j' k k' i') (Finset.mem_univ bad)
  rw [h i j j' k k' i'] at herase
  have hv := R.sub_mem htotal hrest
  rwa [← herase, add_sub_cancel_left] at hv

def shift {R : Type*} [Semiring R] (q : R) (a d : Atom R) : Atom R :=
  ⟨fun i j => a.left i j + q * d.left i j,
   fun i j => a.middle i j + q * d.middle i j,
   fun i j => a.right i j + q * d.right i j⟩

def linearPart {R : Type*} (a d : Atom R) (s : Fin 3) : Atom R :=
  if s = 0 then ⟨d.left, a.middle, a.right⟩
  else if s = 1 then ⟨a.left, d.middle, a.right⟩
  else ⟨a.left, a.middle, d.right⟩

def quotientEntry {R : Type*} [Semiring R] (q : R) (a d : Atom R)
    (i j j' k k' i' : Fin 3) : R :=
  entry (linearPart a d 0) i j j' k k' i' +
    entry (linearPart a d 1) i j j' k k' i' +
    entry (linearPart a d 2) i j j' k k' i' +
    q * (entry (⟨d.left, d.middle, a.right⟩ : Atom R) i j j' k k' i' +
      entry (⟨d.left, a.middle, d.right⟩ : Atom R) i j j' k k' i' +
      entry (⟨a.left, d.middle, d.right⟩ : Atom R) i j j' k k' i') +
    q ^ 2 * entry d i j j' k k' i'

theorem secant_identity {R : Type*} [CommRing R] (q : R) (a d : Atom R)
    (i j j' k k' i' : Fin 3) :
    entry (shift q a d) i j j' k k' i' - entry a i j j' k k' i' =
      q * quotientEntry q a d i j j' k k' i' := by
  simp [entry, shift, quotientEntry, linearPart]
  ring

theorem quotient_reduces_to_three {R S : Type*} [CommRing R] [Semiring S]
    (red : R →+* S) (q : R) (hq : red q = 0) (a d : Atom R)
    (i j j' k k' i' : Fin 3) :
    red (quotientEntry q a d i j j' k k' i') =
      ∑ s : Fin 3, entry (atomMap red (linearPart a d s)) i j j' k k' i' := by
  simp [quotientEntry, hq, Fin.sum_univ_three]

/-- In the normalized two-pole situation, the (n) integral terms plus the
two pole terms become (n+3) rank-one terms after specialization. -/
theorem normalized_two_poles_ge22
    {R K : Type*} [CommRing R] [Field K] {n : ℕ}
    (low : TomarRankGe23) (ι : R →+* K) (injective : Function.Injective ι)
    (red : R →+* ZMod 2) (q : R) (hιq : ι q ≠ 0) (hredq : red q = 0)
    (terms : Fin n → Atom R) (a d : Atom R)
    (h : ∀ i j j' k k' i',
      ι (entry (shift q a d) i j j' k k' i' - entry a i j j' k k' i') =
        ι q * (mmEntry K i j j' k k' i' -
          ∑ s, entry (atomMap ι (terms s)) i j j' k k' i')) :
    22 ≤ n + 2 := by
  have hR : ∀ i j j' k k' i',
      (∑ s, entry (terms s) i j j' k k' i') + quotientEntry q a d i j j' k k' i' =
        mmEntry R i j j' k k' i' := by
    intro i j j' k k' i'
    apply injective
    simp only [map_add, map_sum, map_entry, map_mmEntry]
    apply mul_left_cancel₀ hιq
    rw [mul_add, ← map_mul, ← secant_identity, h]
    ring
  let out : Fin (n + 3) → Atom (ZMod 2) :=
    Fin.addCases (fun s => atomMap red (terms s)) (fun s => atomMap red (linearPart a d s))
  have hout : Decomposition out := by
    intro i j j' k k' i'
    have hr := congrArg red (hR i j j' k k' i')
    simp only [map_add, map_sum, map_entry, map_mmEntry, quotient_reduces_to_three red q hredq] at hr
    simpa only [out, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right] using hr
  have hlength := low.length out hout
  omega

/-- If a common denominator vanishes under reduction, at least two of the
scaled terms have a nonzero residue whenever any one of them does. -/
theorem scaled_lowest_not_unique {R : Type*} [CommRing R] {n : ℕ}
    (red : R →+* ZMod 2) (q : R) (hq : red q = 0)
    (terms : Fin n → Atom R)
    (hscaled : ∀ i j j' k k' i', ∑ s, entry (terms s) i j j' k k' i' =
      q * mmEntry R i j j' k k' i')
    (p : Fin n) (hp : ∃ i j j' k k' i', red (entry (terms p) i j j' k k' i') ≠ 0) :
    ∃ s : Fin n, s ≠ p ∧ ∃ i j j' k k' i', red (entry (terms s) i j j' k k' i') ≠ 0 := by
  classical
  by_contra H
  obtain ⟨i, j, j', k, k', i', hp⟩ := hp
  have hz (s : Fin n) (hs : s ≠ p) : red (entry (terms s) i j j' k k' i') = 0 := by
    by_contra hne
    exact H ⟨s, hs, i, j, j', k, k', i', hne⟩
  have heq := congrArg red (hscaled i j j' k k' i')
  simp only [map_sum, map_mul, hq, zero_mul] at heq
  rw [Finset.sum_eq_single p] at heq
  · exact hp heq
  · intro s _ hs
    exact hz s hs
  · simp

#print axioms lifted_decomposition_ge23
#print axioms remaining_term_integral
#print axioms secant_identity
#print axioms normalized_two_poles_ge22
#print axioms scaled_lowest_not_unique

end Rank22
