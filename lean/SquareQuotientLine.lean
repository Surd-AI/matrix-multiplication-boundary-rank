import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Dimension of the span of singleton directions after two quotient steps

Surd AI. Lean formalization by GPT-6.2 Astra.
-/

namespace Rank22.SquareQuotientLine

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- The span of the images of a finite family under the quotient by `P`. -/
abbrev imageSpan {r : ℕ} (P : Submodule K E) (v : Fin r → E) : Submodule K (E ⧸ P) :=
  Submodule.span K (Set.range fun i ↦ P.mkQ (v i))

/-- The image of the target in the quotient by `P` is the kernel of the
further quotient, restricted to the span of the quotient singleton vectors. -/
theorem finrank_imageSpan_add {r : ℕ} (P D : Submodule K E) (v : Fin r → E)
    (covers : D ≤ P ⊔ Submodule.span K (Set.range v)) :
    Module.finrank K (imageSpan (P ⊔ D) v) +
      Module.finrank K ((P ⊔ D).map P.mkQ) = Module.finrank K (imageSpan P v) := by
  classical
  let W := imageSpan P v
  let T := (P ⊔ D).map P.mkQ
  let f : E ⧸ P →ₗ[K] E ⧸ (P ⊔ D) :=
    P.mapQ (P ⊔ D) LinearMap.id (by simp)
  let q := f.comp W.subtype
  letI : Module.Finite K W := Module.Finite.span_of_finite K (Set.finite_range _)
  have hTW : T ≤ W := by
    have hP := Submodule.map_mono (f := P.mkQ)
      (show P ⊔ D ≤ P ⊔ Submodule.span K (Set.range v) from sup_le le_sup_left covers)
    simpa only [T, W, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq,
      Submodule.map_span, ← Set.range_comp'] using hP
  have hker : LinearMap.ker q = T.comap W.subtype := by
    dsimp [q, f, T]
    rw [LinearMap.ker_comp, Submodule.ker_mapQ, Submodule.comap_id]
  have hqrange : LinearMap.range q = imageSpan (P ⊔ D) v := by
    change LinearMap.range (f.comp W.subtype) = _
    rw [LinearMap.range_comp, Submodule.range_subtype]
    simp only [W, Submodule.map_span, ← Set.range_comp']
    rfl
  have hdim := q.finrank_range_add_finrank_ker
  rwa [hker, (Submodule.comapSubtypeEquivOfLe hTW).finrank_eq, hqrange] at hdim

/-- The occupied target dimensions and the surviving quotient dimensions both
count toward the number of singleton directions. -/
theorem target_add_imageSpan_le {r : ℕ} (P D : Submodule K E) (v : Fin r → E)
    (covers : D ≤ P ⊔ Submodule.span K (Set.range v)) :
    Module.finrank K ((P ⊔ D).map P.mkQ) +
      Module.finrank K (imageSpan (P ⊔ D) v) ≤ r := by
  rw [Nat.add_comm, finrank_imageSpan_add P D v covers]
  simpa only [Fintype.card_fin] using (finrank_range_le_card (R := K) (fun i ↦ P.mkQ (v i)))

/-- A six-dimensional quotient target and at least two new quotient directions
force at least eight singleton vectors, without an upper bound assumption. -/
theorem length_ge_eight {r : ℕ} (P D : Submodule K E) (v : Fin r → E)
    (covers : D ≤ P ⊔ Submodule.span K (Set.range v))
    (target_dim : Module.finrank K ((P ⊔ D).map P.mkQ) = 6)
    (quotient_dim : 2 ≤ Module.finrank K (imageSpan (P ⊔ D) v)) : 8 ≤ r := by
  have h := target_add_imageSpan_le P D v covers
  omega

/-- Six dimensions already occupied by the target leave at most two dimensions
in the further quotient for a family of at most eight vectors. Equality forces
eight vectors whose classes modulo `P` are linearly independent. -/
theorem dimension_bound_and_independence {r : ℕ} (P D : Submodule K E) (v : Fin r → E)
    (covers : D ≤ P ⊔ Submodule.span K (Set.range v))
    (target_dim : Module.finrank K ((P ⊔ D).map P.mkQ) = 6) (count : r ≤ 8) :
    Module.finrank K (imageSpan (P ⊔ D) v) ≤ 2 ∧
    (Module.finrank K (imageSpan (P ⊔ D) v) = 2 →
      r = 8 ∧ LinearIndependent K (fun i ↦ P.mkQ (v i))) := by
  have h := finrank_imageSpan_add P D v covers
  rw [target_dim] at h
  have hspan : Module.finrank K (imageSpan P v) ≤ r := by
    simpa only [Fintype.card_fin] using (finrank_range_le_card (R := K) (fun i ↦ P.mkQ (v i)))
  refine ⟨by omega, fun heq ↦ ⟨by omega, ?_⟩⟩
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  rw [Fintype.card_fin]
  change r = Module.finrank K (imageSpan P v)
  omega

/-- At saturation, at most six selected vectors may lie in `P ⊔ D`.
If six do, their classes modulo `P` already span the quotient target. -/
theorem selected_in_target {r k : ℕ} (P D : Submodule K E) (v : Fin r → E)
    (covers : D ≤ P ⊔ Submodule.span K (Set.range v))
    (target_dim : Module.finrank K ((P ⊔ D).map P.mkQ) = 6) (count : r ≤ 8)
    (saturated : Module.finrank K (imageSpan (P ⊔ D) v) = 2)
    (selected : Fin k ↪ Fin r) (in_target : ∀ i, v (selected i) ∈ P ⊔ D) :
    k ≤ 6 ∧ (k = 6 →
      imageSpan P (fun i ↦ v (selected i)) = (P ⊔ D).map P.mkQ) := by
  have hi := ((dimension_bound_and_independence P D v covers target_dim count).2 saturated).2
  have his : LinearIndependent K (fun i ↦ P.mkQ (v (selected i))) :=
    hi.comp selected selected.injective
  letI : Module.Finite K ((P ⊔ D).map P.mkQ) :=
    Module.finite_of_finrank_pos (by rw [target_dim]; decide)
  have hle : imageSpan P (fun i ↦ v (selected i)) ≤ (P ⊔ D).map P.mkQ := by
    rw [imageSpan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_map_of_mem (in_target i)
  have hdim : Module.finrank K (imageSpan P (fun i ↦ v (selected i))) = k := by
    simpa only [Fintype.card_fin] using finrank_span_eq_card his
  constructor
  · simpa only [hdim, target_dim] using Submodule.finrank_mono hle
  · intro hk
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim, target_dim, hk])

/-- If a target lies outside the span of squares obeying the specified linear
tests, it cannot be covered by a finite family obeying those tests. The map
`square` can be any prescribed realization of the square tensor. -/
theorem no_cover_of_annihilators {S I : Type*} [AddCommGroup S] [Module K S]
    {r : ℕ} (P D : Submodule K S) (square : E → S) (dual : I → E →ₗ[K] K)
    (v : Fin r → E) (annihilated : ∀ i j, dual j (v i) = 0)
    (missing : ¬ D ≤ P ⊔ Submodule.span K {s | ∃ u : E,
      (∀ j, dual j u = 0) ∧ square u = s}) :
    ¬ D ≤ P ⊔ Submodule.span K (Set.range fun i ↦ square (v i)) := by
  intro covers
  apply missing
  refine covers.trans (sup_le_sup_left ?_ P)
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨v i, annihilated i, rfl⟩

end Rank22.SquareQuotientLine

#print axioms Rank22.SquareQuotientLine.finrank_imageSpan_add
#print axioms Rank22.SquareQuotientLine.target_add_imageSpan_le
#print axioms Rank22.SquareQuotientLine.length_ge_eight
#print axioms Rank22.SquareQuotientLine.dimension_bound_and_independence
#print axioms Rank22.SquareQuotientLine.selected_in_target
#print axioms Rank22.SquareQuotientLine.no_cover_of_annihilators
