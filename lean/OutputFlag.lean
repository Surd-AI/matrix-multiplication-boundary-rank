import TwoPole
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases

/-! A 24-term lower bound for a normalized shared flag in the output factors. -/

namespace Rank22.OutputFlag

abbrev I := Fin 3
abbrev Coordinates (F : Type*) := (I × I × I) → F

/-- The exceptional form has an arbitrary first row, a common second-row
direction, and zero third row. The ordinary form is a matrix outer product. -/
inductive Form {F : Type*} [Field F] (r : I → F) (w : M3 F) : Type _
  | ordinary (d e : I → F) (formula : ∀ k i, w k i = d k * e i)
  | exceptional (a : F) (rowOne : ∀ i, w 1 i = a * r i) (rowTwo : ∀ i, w 2 i = 0)

variable {F : Type*} [Field F]

private def pairProbe (b : M3 F) (e : I → F) : Coordinates F →ₗ[F] F :=
  ∑ l : I, ∑ m : I, ∑ i : I, (b l m * e i) • LinearMap.proj (i, l, m)

@[simp] private theorem pairProbe_apply (b : M3 F) (e : I → F) (x : Coordinates F) :
    pairProbe b e x = ∑ l : I, ∑ m : I, ∑ i : I, b l m * e i * x (i, l, m) := by
  simp [pairProbe, LinearMap.sum_apply]

private theorem pairProbe_scale (b : M3 F) (e : I → F) (a : F) (x : Coordinates F) :
    pairProbe b (fun i => a * e i) x = a * pairProbe b e x := by
  simp only [pairProbe_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun i _ => ?_
  ring

private def moment (r : I → F) (l : I) : Coordinates F →ₗ[F] F :=
  ∑ i : I, r i • LinearMap.proj (i, l, (1 : I))

@[simp] private theorem moment_apply (r : I → F) (l : I) (x : Coordinates F) :
    moment r l x = ∑ i : I, r i * x (i, l, (1 : I)) := by
  simp [moment, LinearMap.sum_apply]

private def termMeasure {r : I → F} {w : M3 F} (b : M3 F) (f : Form r w) :
    Coordinates F →ₗ[F] F :=
  match f with
  | .ordinary _ e _ => pairProbe b e
  | .exceptional _ _ _ => pairProbe b (w 0)

/-- One measurement per summand, followed by three measurements of the
common direction in the middle coordinate plane. -/
def measurement {n : ℕ} (a : Fin n → Atom F) (r : I → F)
    (forms : ∀ s, Form r (a s).right) : Coordinates F →ₗ[F] (Sum (Fin n) I → F) :=
  LinearMap.pi (Sum.elim (fun s => termMeasure (a s).middle (forms s)) (moment r))

/-- Reindexing the six entries in the Brent identity gives the identity on 27 coordinates. -/
private theorem flatten_identity {n : ℕ} (a : Fin n → Atom F) (h : Decomposition a)
    (x : Coordinates F) (i j k : I) :
    (∑ s, (a s).left i j * pairProbe (a s).middle ((a s).right k) x) = x (i, j, k) := by
  have reorder :
      (∑ s, (a s).left i j * pairProbe (a s).middle ((a s).right k) x) =
        ∑ l : I, ∑ m : I, ∑ u : I, (∑ s, entry (a s) i j l m k u) * x (u, l, m) := by
    simp only [pairProbe_apply, Finset.mul_sum, Finset.sum_mul, entry]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => by ring
  rw [reorder]
  simp only [h i j _ _ k _]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single i]
      · simp [mmEntry]
      · intro u _ hu
        simp [mmEntry, Ne.symm hu]
      · simp
    · intro m _ hm
      simp [mmEntry, hm]
    · simp
  · intro l _ hl
    simp [mmEntry, Ne.symm hl]
  · simp

private theorem term_off_flag {r : I → F} {w : M3 F} (b : M3 F) (f : Form r w)
    (x : Coordinates F) (zero : termMeasure b f x = 0) (k : I) (hk : k ≠ 1) :
    pairProbe b (w k) x = 0 := by
  cases f with
  | ordinary d e formula =>
      change pairProbe b e x = 0 at zero
      rw [show w k = (fun i => d k * e i) from funext (formula k), pairProbe_scale, zero, mul_zero]
  | exceptional a rowOne rowTwo =>
      have h02 : k = 0 ∨ k = 2 := by fin_cases k <;> simp_all
      rcases h02 with rfl | rfl
      · exact zero
      · rw [show w 2 = (fun _ => 0) from funext rowTwo]
        simp

private theorem pairProbe_common_zero (b : M3 F) (r : I → F) (x : Coordinates F)
    (offFlag : ∀ k : I, k ≠ 1 → ∀ i j : I, x (i, j, k) = 0)
    (zeroMoment : ∀ l, moment r l x = 0) : pairProbe b r x = 0 := by
  simp only [pairProbe_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Finset.sum_eq_single (1 : I)]
  · simp only [mul_assoc, ← Finset.mul_sum, ← moment_apply, zeroMoment, mul_zero]
  · intro m _ hm
    simp only [offFlag m hm, mul_zero, Finset.sum_const_zero]
  · simp

private theorem term_on_flag {r : I → F} {w : M3 F} (b : M3 F) (f : Form r w)
    (x : Coordinates F) (zero : termMeasure b f x = 0) (common : pairProbe b r x = 0) :
    pairProbe b (w 1) x = 0 := by
  cases f with
  | ordinary d e formula =>
      change pairProbe b e x = 0 at zero
      rw [show w 1 = (fun i => d 1 * e i) from funext (formula 1), pairProbe_scale, zero, mul_zero]
  | exceptional a rowOne _ =>
      rw [show w 1 = (fun i => a * r i) from funext rowOne, pairProbe_scale, common, mul_zero]

private theorem zero_of_measurement {n : ℕ} (a : Fin n → Atom F) (h : Decomposition a)
    (r : I → F) (forms : ∀ s, Form r (a s).right) (x : Coordinates F)
    (zero : measurement a r forms x = 0) : x = 0 := by
  have zeroTerm (s : Fin n) : termMeasure (a s).middle (forms s) x = 0 :=
    congrFun zero (Sum.inl s)
  have zeroMoment (l : I) : moment r l x = 0 := congrFun zero (Sum.inr l)
  have offFlag (k : I) (hk : k ≠ 1) (i j : I) : x (i, j, k) = 0 := by
    rw [← flatten_identity a h x i j k]
    exact Finset.sum_eq_zero fun s _ => by
      rw [term_off_flag (a s).middle (forms s) x (zeroTerm s) k hk, mul_zero]
  funext v
  obtain ⟨i, j, k⟩ := v
  change x (i, j, k) = 0
  by_cases hk : k = 1
  · subst k
    rw [← flatten_identity a h x i j 1]
    exact Finset.sum_eq_zero fun s _ => by
      rw [term_on_flag (a s).middle (forms s) x (zeroTerm s)
        (pairProbe_common_zero (a s).middle r x offFlag zeroMoment), mul_zero]
  · exact offFlag k hk i j

theorem measurement_injective {n : ℕ} (a : Fin n → Atom F) (h : Decomposition a)
    (r : I → F) (forms : ∀ s, Form r (a s).right) :
    Function.Injective (measurement a r forms) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply zero_of_measurement a h r forms
  rw [map_sub, hxy, sub_self]

theorem ge24 {n : ℕ} (a : Fin n → Atom F) (h : Decomposition a)
    (r : I → F) (forms : ∀ s, Form r (a s).right) : 24 ≤ n := by
  classical
  have dim := LinearMap.finrank_le_finrank_of_injective (measurement_injective a h r forms)
  rw [Module.finrank_eq_card_basis (Pi.basisFun F (I × I × I)),
      Module.finrank_eq_card_basis (Pi.basisFun F (Sum (Fin n) I))] at dim
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, I] at dim
  omega

/-- A hypothesis stated directly as a disjunction of the two output shapes. -/
theorem ge24_of_normalized {n : ℕ} (a : Fin n → Atom F) (h : Decomposition a)
    (r : I → F)
    (forms : ∀ s, (∃ d e : I → F, ∀ k i, (a s).right k i = d k * e i) ∨
      (∃ t : F, (∀ i, (a s).right 1 i = t * r i) ∧ (∀ i, (a s).right 2 i = 0))) :
    24 ≤ n := by
  have existsForm (s : Fin n) : Nonempty (Form r (a s).right) := by
    rcases forms s with ⟨d, e, formula⟩ | ⟨t, rowOne, rowTwo⟩
    · exact ⟨.ordinary d e formula⟩
    · exact ⟨.exceptional t rowOne rowTwo⟩
  exact ge24 a h r fun s => Classical.choice (existsForm s)

#print axioms measurement_injective
#print axioms ge24
#print axioms ge24_of_normalized

end Rank22.OutputFlag
