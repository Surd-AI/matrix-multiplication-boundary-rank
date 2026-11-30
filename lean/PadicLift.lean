import TwoPole
import Mathlib.NumberTheory.Padics.RingHoms

/-! # Concrete specialization for rational coefficients inside the 2-adics -/

namespace Rank22

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev Z₂ := ℤ_[2]
abbrev Q₂ := ℚ_[2]

abbrev padicInclusion : Z₂ →+* Q₂ := algebraMap Z₂ Q₂
abbrev padicResidue : Z₂ →+* ZMod 2 := PadicInt.toZMod
abbrev rationalInclusion : ℚ →+* Q₂ := Rat.castHom Q₂

theorem padicInclusion_injective : Function.Injective padicInclusion := by
  intro a b h
  apply Subtype.ext
  simpa only [padicInclusion, PadicInt.algebraMap_apply] using h

/-- The rationals whose images lie in the 2-adic integer subring. -/
def TwoIntegral : Subring ℚ := padicInclusion.range.comap rationalInclusion

theorem rational_integral_ge23 {n : ℕ} (low : TomarRankGe23)
    (rational : Fin n → Atom ℚ) (integral : Fin n → Atom Z₂)
    (h : Decomposition rational)
    (hlift : ∀ s i j j' k k' i',
      padicInclusion (entry (integral s) i j j' k k' i') =
        rationalInclusion (entry (rational s) i j j' k k' i')) :
    23 ≤ n := by
  apply lifted_decomposition_ge23 low padicInclusion padicInclusion_injective
    padicResidue (fun s => atomMap rationalInclusion (rational s)) integral (h.map rationalInclusion)
  simpa only [map_entry] using hlift

def liftOddDenominator (q : ℚ) (h : ¬ 2 ∣ q.den) : Z₂ :=
  ⟨q, Padic.norm_rat_le_one h⟩

theorem mem_twoIntegral_iff_norm (q : ℚ) : q ∈ TwoIntegral ↔ ‖(q : Q₂)‖ ≤ 1 := by
  change (∃ z : Z₂, padicInclusion z = rationalInclusion q) ↔ _
  constructor
  · rintro ⟨z, hz⟩
    change ‖rationalInclusion q‖ ≤ 1
    rw [← hz, PadicInt.algebraMap_apply]
    exact z.property
  · intro h
    exact ⟨⟨q, h⟩, rfl⟩

theorem mem_twoIntegral_iff_odd_denominator (q : ℚ) : q ∈ TwoIntegral ↔ ¬ 2 ∣ q.den := by
  rw [mem_twoIntegral_iff_norm]
  refine ⟨fun h => ?_, fun h => Padic.norm_rat_le_one h⟩
  simpa [Nat.Prime.coprime_iff_not_dvd Nat.prime_two] using
    PadicInt.isUnit_iff.mp (PadicInt.isUnit_den q h)

theorem rational_odd_denominators_ge23 {n : ℕ} (low : TomarRankGe23)
    (rational : Fin n → Atom ℚ) (h : Decomposition rational)
    (hleft : ∀ s i j, ¬ 2 ∣ ((rational s).left i j).den)
    (hmiddle : ∀ s i j, ¬ 2 ∣ ((rational s).middle i j).den)
    (hright : ∀ s i j, ¬ 2 ∣ ((rational s).right i j).den) :
    23 ≤ n := by
  let lifted (s : Fin n) : Atom Z₂ :=
    ⟨fun i j => liftOddDenominator ((rational s).left i j) (hleft s i j),
     fun i j => liftOddDenominator ((rational s).middle i j) (hmiddle s i j),
     fun i j => liftOddDenominator ((rational s).right i j) (hright s i j)⟩
  apply rational_integral_ge23 low rational lifted h
  intro s i j j' k k' i'
  simp [entry, lifted, liftOddDenominator, padicInclusion, rationalInclusion,
    PadicInt.algebraMap_apply]

theorem rational_remaining_term_integral {n : ℕ}
    (a : Fin n → Atom ℚ) (h : Decomposition a) (p : Fin n)
    (others : ∀ s, s ≠ p → ∀ i j j' k k' i', entry (a s) i j j' k k' i' ∈ TwoIntegral) :
    ∀ i j j' k k' i', entry (a p) i j j' k k' i' ∈ TwoIntegral :=
  remaining_term_integral TwoIntegral a h p others

private theorem pow_residue_zero {e : ℕ} (he : 0 < e) :
    padicResidue ((2 : Z₂) ^ e) = 0 := by
  rw [map_pow, map_ofNat, show (2 : ZMod 2) = 0 by decide, zero_pow (Nat.ne_of_gt he)]

/-- The normalized secant of two rational pole terms, with common denominator
(2^e), gives at most one extra term after reduction. -/
theorem dyadic_normalized_two_poles_ge22 {n e : ℕ} (he : 0 < e)
    (low : TomarRankGe23) (terms : Fin n → Atom Z₂) (a d : Atom Z₂)
    (h : ∀ i j j' k k' i',
      padicInclusion (entry (shift ((2 : Z₂) ^ e) a d) i j j' k k' i' -
        entry a i j j' k k' i') =
        padicInclusion ((2 : Z₂) ^ e) * (mmEntry Q₂ i j j' k k' i' -
          ∑ s, entry (atomMap padicInclusion (terms s)) i j j' k k' i')) :
    22 ≤ n + 2 := by
  have hq : padicInclusion ((2 : Z₂) ^ e) ≠ 0 := by
    rw [map_pow, map_ofNat]
    exact pow_ne_zero e two_ne_zero
  exact normalized_two_poles_ge22 low padicInclusion padicInclusion_injective
    padicResidue _ hq (pow_residue_zero he) terms a d h

theorem dyadic_scaled_lowest_not_unique {n e : ℕ} (he : 0 < e)
    (terms : Fin n → Atom Z₂)
    (hscaled : ∀ i j j' k k' i', ∑ s, entry (terms s) i j j' k k' i' =
      (2 : Z₂) ^ e * mmEntry Z₂ i j j' k k' i')
    (p : Fin n) (hp : ∃ i j j' k k' i', padicResidue (entry (terms p) i j j' k k' i') ≠ 0) :
    ∃ s : Fin n, s ≠ p ∧
      ∃ i j j' k k' i', padicResidue (entry (terms s) i j j' k k' i') ≠ 0 :=
  scaled_lowest_not_unique padicResidue _ (pow_residue_zero he) terms hscaled p hp

#print axioms rational_integral_ge23
#print axioms rational_odd_denominators_ge23
#print axioms mem_twoIntegral_iff_odd_denominator
#print axioms rational_remaining_term_integral
#print axioms dyadic_normalized_two_poles_ge22
#print axioms dyadic_scaled_lowest_not_unique

end

end Rank22
