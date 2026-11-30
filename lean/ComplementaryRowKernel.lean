import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Complementary-row obstructions at nine plane-supported factors

Surd AI. Lean formalization by GPT-6.2 Astra.
-/

namespace Rank22.ComplementaryRowKernel

variable {K V B I : Type*} [Field K]
variable [AddCommGroup V] [Module K V] [Module.Finite K V]
variable [AddCommGroup B] [Module K B] [Module.Finite K B]

abbrev TwoRows (K V B : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup B] [Module K B] :=
  (V →ₗ[K] B) × (V →ₗ[K] B)

omit [Module.Finite K V] [Module.Finite K B] in
/-- If another full right-factor group annihilates a fixed nonzero inner
covector on every column, that column of the first group cannot be onto. -/
theorem not_surjective_of_annihilator (G : Submodule K B) (column : B →ₗ[K] V)
    (f : V →ₗ[K] K) (nonzero : f ≠ 0) (vanishes : ∀ b ∈ G, f (column b) = 0) :
    ¬ Function.Surjective (column.comp G.subtype) := by
  intro h
  apply nonzero
  ext v
  obtain ⟨b,rfl⟩ := h v
  exact vanishes b b.property

/-- Rank-one grouping of a saturated one-row image supplies right-factor
subspaces `G` and a sum of kernel pieces. The three scalar identities cannot
be independent when two row readings form a coordinate basis on the plane.
The mutual-annihilator hypothesis is the property supplied by the dual basis
of the full one-row multiplication tensor. -/
theorem no_three_independent_scalar_columns
    (N : Submodule K (TwoRows K V B)) (pieces : I → Submodule K (TwoRows K V B))
    (sumPieces : (⨆ a, pieces a) = N)
    (G : I → Submodule K B) (dimensions : ∀ a, Module.finrank K (G a) ≤ Module.finrank K V)
    (column : Fin 3 → B →ₗ[K] V)
    (readRow : Fin 3 → TwoRows K V B → V →ₗ[K] B)
    (readOne : ∀ x, readRow 1 x = x.1)
    (readTwo : ∀ x, readRow 2 x = x.2)
    (supported : ∀ a (x : TwoRows K V B), x ∈ pieces a →
      ∀ i v, readRow i x v ∈ G a)
    (opposite : ∀ a b, a ≠ b → Module.finrank K (G b) = Module.finrank K V →
      ∀ i, ¬ Function.Surjective ((column i).comp (G a).subtype))
    (alpha : N →ₗ[K] (Fin 3 → K)) (alphaBijective : Function.Bijective alpha)
    (identity : ∀ x : N, ∀ i, (column i).comp (readRow i x) =
      alpha x i • (LinearMap.id : V →ₗ[K] V)) : False := by
  classical
  let onto (a : I) (i : Fin 3) := Function.Surjective ((column i).comp (G a).subtype)
  have piece_le (a : I) : pieces a ≤ N := by
    rw [← sumPieces]
    exact le_iSup pieces a
  have onto_of_scalar (a : I) (x : N) (hx : (x : TwoRows K V B) ∈ pieces a)
      (i : Fin 3) (hn : alpha x i ≠ 0) : onto a i := by
    intro v
    let pre := (alpha x i)⁻¹ • v
    refine ⟨⟨readRow i x pre,supported a x hx i pre⟩,?_⟩
    change column i (readRow i x pre) = v
    have he := congrArg (fun f : V →ₗ[K] V ↦ f pre) (identity x i)
    simpa [pre, smul_smul, hn] using he
  have active (a : I) (hne : pieces a ≠ ⊥) :
      Module.finrank K (G a) = Module.finrank K V ∧ ∃ i, onto a i := by
    obtain ⟨x,hx,hx0⟩ : ∃ x : TwoRows K V B, x ∈ pieces a ∧ x ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hne (bot_unique fun x hx ↦ by simpa using hn x hx)
    let xN : N := ⟨x,piece_le a hx⟩
    have hα : ∃ i, alpha xN i ≠ 0 := by
      by_contra hn
      push Not at hn
      have hh : alpha xN = 0 := funext hn
      have he : xN = 0 := alphaBijective.injective (hh.trans alpha.map_zero.symm)
      exact hx0 (congrArg Subtype.val he)
    obtain ⟨i,hi⟩ := hα
    have h := onto_of_scalar a xN hx i hi
    exact ⟨le_antisymm (dimensions a) (LinearMap.finrank_le_finrank_of_surjective h),i,h⟩
  obtain ⟨z,hz⟩ := alphaBijective.surjective (Pi.single (0 : Fin 3) (1 : K))
  have znz : (z : TwoRows K V B) ≠ 0 := by
    intro h
    have hz0 : z = 0 := Subtype.ext h
    have hc := congrFun hz (0 : Fin 3)
    simp [hz0] at hc
  obtain ⟨a,ha⟩ : ∃ a, pieces a ≠ ⊥ := by
    by_contra h
    push Not at h
    have nbot : N = ⊥ := by rw [← sumPieces]; simp [h]
    have hm := (le_of_eq nbot) z.property
    exact znz (by simpa using hm)
  obtain ⟨dims,i,onto_i⟩ := active a ha
  have other (b : I) (hab : a ≠ b) : pieces b = ⊥ := by
    by_contra h
    exact opposite a b hab (active b h).1 i onto_i
  have included : N ≤ pieces a := by
    rw [← sumPieces]
    apply iSup_le
    intro b
    by_cases h : a = b
    · subst b
      exact le_rfl
    · rw [other b h]
      exact bot_le
  have injective (i : Fin 3) : Function.Injective ((column i).comp (G a).subtype) := by
    obtain ⟨x,hx⟩ := alphaBijective.surjective (Pi.single i (1 : K))
    have hn : alpha x i ≠ 0 := by rw [hx]; simp
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr
      (onto_of_scalar a x (included x.property) i hn)
  have vanishes (i : Fin 3) (hi : i ≠ 0) : readRow i z = 0 := by
    apply LinearMap.ext
    intro v
    let x : G a := ⟨readRow i z v,supported a z (included z.property) i v⟩
    have h : (column i).comp (G a).subtype x = (column i).comp (G a).subtype 0 := by
      have he := congrArg (fun f : V →ₗ[K] V ↦ f v) (identity z i)
      change column i (readRow i z v) = _
      simpa [hz,Pi.single_eq_of_ne hi] using he
    exact congrArg Subtype.val (injective i h)
  exact znz (Prod.ext ((readOne z).symm.trans (vanishes 1 (by decide)))
    ((readTwo z).symm.trans (vanishes 2 (by decide))))

section Deficient

variable {E F : Type*} [AddCommGroup E] [Module K E]
variable [AddCommGroup F] [Module K F]

/-- A two-dimensional projected kernel image is carried by one active group.
The group contributes exactly five original pairs when its one-row image
dimension is three and projection is injective on its kernel piece. -/
theorem five_atom_group_after_projection
    (N : Submodule K E) (pieces : I → Submodule K E) (sumPieces : (⨆ a, pieces a) = N)
    (G : I → Submodule K B) (dimensions : ∀ a, Module.finrank K (G a) ≤ Module.finrank K V)
    (column : B →ₗ[K] V) (beta : E →ₗ[K] F)
    (dimV : Module.finrank K V = 3) (rankBeta : Module.finrank K (N.map beta) = 2)
    (onto_if_active : ∀ a, (pieces a).map beta ≠ ⊥ →
      Function.Surjective (column.comp (G a).subtype))
    (opposite : ∀ a b, a ≠ b → Module.finrank K (G b) = Module.finrank K V →
      ¬ Function.Surjective (column.comp (G a).subtype))
    (inj_if_full : ∀ a, Function.Injective (column.comp (G a).subtype) →
      Function.Injective (beta.domRestrict (pieces a)))
    (counts : I → ℕ) (group_formula : ∀ a, counts a =
      Module.finrank K (G a) + Module.finrank K (pieces a)) :
    ∃ a, counts a = 5 ∧ (pieces a).map beta = N.map beta := by
  classical
  let images (a : I) := (pieces a).map beta
  have hsum : (⨆ a, images a) = N.map beta := by
    rw [← sumPieces, Submodule.map_iSup]
  have hnonzero : N.map beta ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at rankBeta
    omega
  obtain ⟨a,ha⟩ : ∃ a, images a ≠ ⊥ := by
    by_contra h
    push Not at h
    exact hnonzero (hsum.symm.trans (by simp [h]))
  have full (b : I) (hb : images b ≠ ⊥) :
      Module.finrank K (G b) = Module.finrank K V :=
    le_antisymm (dimensions b) (LinearMap.finrank_le_finrank_of_surjective (onto_if_active b hb))
  have other (b : I) (hab : a ≠ b) : images b = ⊥ := by
    by_contra hb
    exact opposite a b hab (full b hb) (onto_if_active a ha)
  have hreached : images a = N.map beta := by
    rw [← hsum]
    apply le_antisymm (le_iSup images a)
    apply iSup_le
    intro b
    by_cases h : a = b
    · subst b
      exact le_rfl
    · rw [other b h]
      exact bot_le
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (full a ha)).mpr
    (onto_if_active a ha)
  have hdim := LinearMap.finrank_range_of_inj (inj_if_full a hi)
  rw [LinearMap.range_domRestrict] at hdim
  change Module.finrank K (images a) = Module.finrank K (pieces a) at hdim
  rw [hreached, rankBeta] at hdim
  refine ⟨a,?_,hreached⟩
  rw [group_formula,full a ha,dimV,← hdim]

end Deficient

section Flattening

variable {F : Type*} [Field F]

/-- The two independent row identity slices with three inner coordinates
require at least six pure pairs by their common left flattening. -/
theorem two_row_identity_needs_six {r : ℕ}
    (u : Fin r → Fin 2 × Fin 3 → F) (v : Fin r → Fin 3 → F) (w : Fin r → Fin 2 → F)
    (h : ∀ i j k out, (∑ s, u s (i,j) * v s k * w s out) =
      if i = out ∧ j = k then 1 else 0) : 6 ≤ r := by
  classical
  let P := Submodule.span F (Set.range u)
  have inside (p : Fin 2 × Fin 3) : (Pi.basisFun F (Fin 2 × Fin 3)) p ∈ P := by
    have hrep : (∑ s, (v s p.2 * w s p.1) • u s) = (Pi.basisFun F (Fin 2 × Fin 3)) p := by
      funext q
      have he : (if q.1 = p.1 ∧ q.2 = p.2 then (1 : F) else 0) =
          (Pi.basisFun F (Fin 2 × Fin 3)) p q := by
        by_cases hqp : q = p
        · subst q
          simp
        · have hn : ¬ (q.1 = p.1 ∧ q.2 = p.2) := fun e ↦ hqp (Prod.ext e.1 e.2)
          simp [hn, Pi.single_eq_of_ne hqp]
      rw [← he]
      simpa [Finset.sum_apply, mul_assoc, mul_comm, mul_left_comm] using h q.1 q.2 p.2 p.1
    rw [← hrep]
    exact Submodule.sum_mem _ fun s _ ↦ P.smul_mem _ (Submodule.subset_span ⟨s,rfl⟩)
  have hp : P = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun F (Fin 2 × Fin 3)).span_eq, Submodule.span_le]
    rintro _ ⟨p,rfl⟩
    exact inside p
  have dim := finrank_range_le_card (R := F) u
  rw [Fintype.card_fin] at dim
  change Module.finrank F P ≤ r at dim
  rw [hp, finrank_top, Module.finrank_pi] at dim
  simpa [Fintype.card_prod] using dim

end Flattening

end Rank22.ComplementaryRowKernel

#print axioms Rank22.ComplementaryRowKernel.not_surjective_of_annihilator
#print axioms Rank22.ComplementaryRowKernel.no_three_independent_scalar_columns
#print axioms Rank22.ComplementaryRowKernel.five_atom_group_after_projection
#print axioms Rank22.ComplementaryRowKernel.two_row_identity_needs_six
