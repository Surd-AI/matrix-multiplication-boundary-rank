import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Rank of the defect of a split linear map and of its blocks

Surd AI. Lean formalization by GPT-6.2 Astra.
-/

namespace Rank22.CrossRankExcess

section Abstract

variable {K H T U V : Type*} [Field K]
variable [AddCommGroup H] [Module K H] [Module.Finite K H]
variable [AddCommGroup T] [Module K T] [Module.Finite K T]
variable [AddCommGroup U] [Module K U]
variable [AddCommGroup V] [Module K V]

/-- The complement of the idempotent obtained from a split surjection. -/
def defect (X : H →ₗ[K] T) (Y : T →ₗ[K] H) : H →ₗ[K] H :=
  LinearMap.id - Y.comp X

omit [Module.Finite K H] [Module.Finite K T] in
theorem range_defect_eq_ker (X : H →ₗ[K] T) (Y : T →ₗ[K] H)
    (hXY : X.comp Y = LinearMap.id) : LinearMap.range (defect X Y) = LinearMap.ker X := by
  have hpoint (t : T) : X (Y t) = t := congrArg (fun f : T →ₗ[K] T ↦ f t) hXY
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change X (x - Y (X x)) = 0
    rw [map_sub, hpoint, sub_self]
  · intro x hx
    have hzero : X x = 0 := hx
    refine ⟨x, ?_⟩
    change x - Y (X x) = x
    rw [hzero, map_zero, sub_zero]

/-- The entire defect has rank equal to the difference of the dimensions. -/
theorem finrank_range_defect (X : H →ₗ[K] T) (Y : T →ₗ[K] H)
    (hXY : X.comp Y = LinearMap.id) :
    Module.finrank K (LinearMap.range (defect X Y)) = Module.finrank K H - Module.finrank K T := by
  have hsurj : Function.Surjective X := fun t ↦ ⟨Y t,
    congrArg (fun f : T →ₗ[K] T ↦ f t) hXY⟩
  have hdim := X.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hdim
  rw [range_defect_eq_ker X Y hXY]
  omega

/-- The same bound applies after arbitrary restrictions and projections. -/
theorem finrank_range_defect_block_le (X : H →ₗ[K] T) (Y : T →ₗ[K] H)
    (hXY : X.comp Y = LinearMap.id) (projection : H →ₗ[K] V) (inclusion : U →ₗ[K] H) :
    Module.finrank K (LinearMap.range (projection.comp ((defect X Y).comp inclusion))) ≤
      Module.finrank K H - Module.finrank K T := by
  rw [LinearMap.range_comp, ← finrank_range_defect X Y hXY]
  exact (Submodule.finrank_map_le _ _).trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range inclusion (defect X Y)))

/-- A diagonal block of the compressed map differs from the identity by
at most the rank of the full defect. -/
theorem finrank_range_diagonal_defect_le (X : H →ₗ[K] T) (Y : T →ₗ[K] H)
    (hXY : X.comp Y = LinearMap.id) (projection : H →ₗ[K] V) (inclusion : V →ₗ[K] H)
    (hblock : projection.comp inclusion = LinearMap.id) :
    Module.finrank K (LinearMap.range
      (LinearMap.id - projection.comp ((Y.comp X).comp inclusion))) ≤
      Module.finrank K H - Module.finrank K T := by
  have hb := finrank_range_defect_block_le X Y hXY projection inclusion
  rw [defect, LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_sub, hblock] at hb
  exact hb

/-- An off-diagonal block of the compressed map has rank at most the defect. -/
theorem finrank_range_off_diagonal_le (X : H →ₗ[K] T) (Y : T →ₗ[K] H)
    (hXY : X.comp Y = LinearMap.id) (projection : H →ₗ[K] V) (inclusion : U →ₗ[K] H)
    (hblock : projection.comp inclusion = 0) :
    Module.finrank K (LinearMap.range (projection.comp ((Y.comp X).comp inclusion))) ≤
      Module.finrank K H - Module.finrank K T := by
  have hb := finrank_range_defect_block_le X Y hXY projection inclusion
  rw [defect, LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_sub, hblock,
    zero_sub, LinearMap.range_neg] at hb
  exact hb

end Abstract

section Saturated

variable {K : Type*} [Field K]

/-- At rank saturation, one invertible output excludes every other output
factor of rank at least two. The two supplied identities are the diagonal
and cross-product equations obtained after expanding the physical blocks. -/
theorem other_rank_le_one (Ws As Bs Wt At Bt : Matrix (Fin 3) (Fin 3) K)
    (hWs : IsUnit Ws.det)
    (hdiagS : Ws * As * Bs * Ws = Ws)
    (hdiagT : Wt * At * Bt * Wt = Wt)
    (hoff : Ws * At * Bs * Wt = 0) : Wt.rank ≤ 1 := by
  have hleft : As * Bs * Ws = 1 := by
    calc
      As * Bs * Ws = Ws⁻¹ * (Ws * (As * Bs * Ws)) :=
        (Matrix.nonsing_inv_mul_cancel_left Ws _ hWs).symm
      _ = Ws⁻¹ * Ws := by simpa only [Matrix.mul_assoc] using
        (congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ Ws⁻¹ * M) hdiagS)
      _ = 1 := Matrix.nonsing_inv_mul Ws hWs
  have hunit : IsUnit Bs.det := by
    have hdet := congrArg Matrix.det hleft
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_of_mul_eq_one Bs.det (Ws.det * As.det) (by
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hdet)
  have hzero : At * Bs * Wt = 0 := by
    calc
      At * Bs * Wt = Ws⁻¹ * (Ws * (At * Bs * Wt)) :=
        (Matrix.nonsing_inv_mul_cancel_left Ws _ hWs).symm
      _ = Ws⁻¹ * 0 := by simpa only [Matrix.mul_assoc] using
        (congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ Ws⁻¹ * M) hoff)
      _ = 0 := Matrix.mul_zero _
  have hadd := Matrix.rank_add_rank_le_card_of_mul_eq_zero hzero
  rw [Matrix.rank_mul_eq_left_of_isUnit_det At Bs hunit, Fintype.card_fin] at hadd
  have hdiag := (Matrix.rank_mul_le_left (Wt * At * Bt) Wt).trans
    ((Matrix.rank_mul_le_left (Wt * At) Bt).trans (Matrix.rank_mul_le_right Wt At))
  rw [hdiagT] at hdiag
  omega

/-- Apply the saturated physical block identities to the whole given rank
profile, without a bound on multiplicities or a fixed factor bank. -/
theorem short_sum_no_invertible {r : ℕ} (A B W : Fin r → Matrix (Fin 3) (Fin 3) K)
    (hr : r ≤ 24) (hsum : ∑ s, (W s).rank = 27)
    (hdiag : ∀ s, W s * A s * B s * W s = W s)
    (hoff : ∀ s t, s ≠ t → W s * A t * B s * W t = 0) :
    ∀ s, ¬ IsUnit (W s).det := by
  intro s hs
  classical
  have hothers : ∀ t, t ≠ s → (W t).rank ≤ 1 := by
    intro t hts
    exact other_rank_le_one (W s) (A s) (B s) (W t) (A t) (B t)
      hs (hdiag s) (hdiag t) (hoff s t (Ne.symm hts))
  have hsum_bound : ∑ t, (W t).rank ≤ ∑ t : Fin r, (if t = s then 3 else 1 : ℕ) := by
    apply Finset.sum_le_sum
    intro t _
    by_cases hts : t = s
    · simpa only [hts, if_pos rfl] using (W s).rank_le_width
    · simpa only [if_neg hts] using hothers t hts
  have hsum_card : (∑ t : Fin r, (if t = s then 3 else 1 : ℕ)) = r + 2 := by
    have hsplit : (fun t : Fin r ↦ (if t = s then 3 else 1 : ℕ)) =
        fun t : Fin r ↦ 1 + (if t = s then 2 else 0 : ℕ) := by
      funext t
      split <;> rfl
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite_eq']
    simp
  rw [hsum, hsum_card] at hsum_bound
  omega

end Saturated

end Rank22.CrossRankExcess

#print axioms Rank22.CrossRankExcess.range_defect_eq_ker
#print axioms Rank22.CrossRankExcess.finrank_range_defect
#print axioms Rank22.CrossRankExcess.finrank_range_defect_block_le
#print axioms Rank22.CrossRankExcess.finrank_range_diagonal_defect_le
#print axioms Rank22.CrossRankExcess.finrank_range_off_diagonal_le
#print axioms Rank22.CrossRankExcess.other_rank_le_one
#print axioms Rank22.CrossRankExcess.short_sum_no_invertible
