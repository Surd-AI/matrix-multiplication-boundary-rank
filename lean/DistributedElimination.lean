import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! Distributed deletion for three-factor tensor decompositions over a field. -/

open scoped BigOperators TensorProduct

namespace Rank22.DistributedElimination

variable {K A B C : Type*} [Field K]
variable [AddCommGroup A] [Module K A]
variable [AddCommGroup B] [Module K B]
variable [AddCommGroup C] [Module K C]

/-- A subspace has a projection fixing it and killing any specified disjoint subspace. -/
theorem exists_projection {p q : Submodule K A} (h : Disjoint p q) :
    ∃ f : A →ₗ[K] A,
      (∀ x, x ∈ p → f x = x) ∧ (∀ x, x ∈ q → f x = 0) ∧ ∀ x, f x ∈ p := by
  obtain ⟨q', hle, hc⟩ := h.symm.exists_isCompl
  exact ⟨p.projection q' hc.symm,
    fun x hx ↦ Submodule.projection_apply_left hc.symm ⟨x, hx⟩,
    fun x hx ↦ (Submodule.projection_apply_eq_zero_iff hc.symm).2 (hle hx),
    Submodule.projection_apply_mem hc.symm⟩

/-- Independence in the quotient makes the original factors' span disjoint from the core. -/
theorem disjoint_span_of_quotient_independent {ι : Type*} (p : Submodule K A)
    (a : ι → A) (h : LinearIndependent K (fun i ↦ p.mkQ (a i))) :
    Disjoint p (Submodule.span K (Set.range a)) := by
  rw [disjoint_iff_inf_le]
  intro x hx
  have hpx : p.mkQ x = 0 := by
    change x ∈ LinearMap.ker p.mkQ
    rw [Submodule.ker_mkQ]
    exact hx.1
  obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx.2
  have hcomb : Finsupp.linearCombination K (fun i ↦ p.mkQ (a i)) l = 0 := by
    rw [← hpx, ← hl]
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  have hlzero := (linearIndependent_iff.mp h) l hcomb
  simp [← hl, hlzero]

def pure (a : A) (b : B) (c : C) : A ⊗[K] (B ⊗[K] C) :=
  a ⊗ₜ[K] (b ⊗ₜ[K] c)

/-- Distributed deletion over a field with the independent quotient factors specified.
The factors of the displayed core have membership in the three core subspaces.
Each displayed extra term has either its second or its third factor in the corresponding
specified disjoint subspace. Any candidate decomposition with `d` independent first-slot
quotient factors gives a decomposition of the core supported on exactly `r-d` indices.
The remaining pure terms may include zero terms. -/
theorem delete_independent {r d m n : ℕ}
    {pA : Submodule K A} {pB qB : Submodule K B} {pC qC : Submodule K C}
    (a₀ : Fin m → A) (b₀ : Fin m → B) (c₀ : Fin m → C)
    (aₑ : Fin n → A) (bₑ : Fin n → B) (cₑ : Fin n → C)
    (a : Fin r → A) (b : Fin r → B) (c : Fin r → C)
    (chosen : Fin d ↪ Fin r)
    (h₀ : ∀ i, a₀ i ∈ pA ∧ b₀ i ∈ pB ∧ c₀ i ∈ pC)
    (hB : Disjoint pB qB) (hC : Disjoint pC qC)
    (hₑ : ∀ i, bₑ i ∈ qB ∨ cₑ i ∈ qC)
    (hchosen : LinearIndependent K (fun i ↦ pA.mkQ (a (chosen i))))
    (h : (∑ i, pure (K := K) (a i) (b i) (c i)) =
      (∑ i, pure (K := K) (a₀ i) (b₀ i) (c₀ i)) +
      ∑ i, pure (K := K) (aₑ i) (bₑ i) (cₑ i)) :
    ∃ (s : Finset (Fin r)) (fA : A →ₗ[K] A) (fB : B →ₗ[K] B) (fC : C →ₗ[K] C),
      s.card + d = r ∧ (∀ x, fA x ∈ pA) ∧ (∀ x, fB x ∈ pB) ∧ (∀ x, fC x ∈ pC) ∧
      (∑ i ∈ s, pure (K := K) (fA (a i)) (fB (b i)) (fC (c i))) =
        ∑ i, pure (K := K) (a₀ i) (b₀ i) (c₀ i) := by
  classical
  let qA := Submodule.span K (Set.range fun i ↦ a (chosen i))
  obtain ⟨fA, fixA, killA, rangeA⟩ := exists_projection
    (disjoint_span_of_quotient_independent pA (fun i ↦ a (chosen i)) hchosen)
  obtain ⟨fB, fixB, killB, rangeB⟩ := exists_projection hB
  obtain ⟨fC, fixC, killC, rangeC⟩ := exists_projection hC
  let killed : Finset (Fin r) := Finset.univ.map chosen
  let retained : Finset (Fin r) := Finset.univ \ killed
  let f : (A ⊗[K] (B ⊗[K] C)) →ₗ[K] A ⊗[K] (B ⊗[K] C) :=
    TensorProduct.map fA (TensorProduct.map fB fC)
  have map_pure (x : A) (y : B) (z : C) :
      f (pure x y z) = pure (fA x) (fB y) (fC z) := by
    simp [f, pure, TensorProduct.map_tmul]
  have hcard : retained.card + d = r := by
    simpa [retained, killed] using
      (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ killed))
  have hcore : ∀ i, f (pure (a₀ i) (b₀ i) (c₀ i)) = pure (a₀ i) (b₀ i) (c₀ i) := by
    intro i
    rcases h₀ i with ⟨ha, hb, hc⟩
    simp [map_pure, fixA _ ha, fixB _ hb, fixC _ hc]
  have hextra : ∀ i, f (pure (aₑ i) (bₑ i) (cₑ i)) = 0 := by
    intro i
    rcases hₑ i with hb | hc
    · rw [map_pure, killB _ hb]
      simp [pure]
    · rw [map_pure, killC _ hc]
      simp [pure]
  have hdead : ∀ i ∈ killed, f (pure (a i) (b i) (c i)) = 0 := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    have hj : a (chosen j) ∈ qA := Submodule.subset_span ⟨j, rfl⟩
    rw [map_pure, killA _ hj]
    simp [pure]
  have drop : (∑ i ∈ retained, f (pure (a i) (b i) (c i))) =
      ∑ i, f (pure (a i) (b i) (c i)) := by
    apply Finset.sum_subset Finset.sdiff_subset
    intro i _ hi
    apply hdead i
    simpa [retained] using hi
  refine ⟨retained, fA, fB, fC, hcard, rangeA, rangeB, rangeC, ?_⟩
  have hm := congrArg f h
  simp only [map_add, map_sum] at hm
  rw [← drop] at hm
  simp only [hcore, hextra, Finset.sum_const_zero, add_zero] at hm
  simpa only [map_pure] using hm

/-- An indexed spanning family contains an independent subfamily of any size up to
the dimension of its span. -/
theorem exists_independent_indices {r d : ℕ} (v : Fin r → A)
    (hd : d ≤ Module.finrank K (Submodule.span K (Set.range v))) :
    ∃ e : Fin d ↪ Fin r, LinearIndependent K (v ∘ e) := by
  letI := Module.Finite.span_of_finite K (Set.finite_range v)
  obtain ⟨u, hu, _, hlin⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range v)
  choose f hf using hu
  let g : Fin d → Fin r := f ∘ Fin.castLEEmb hd
  have hg : ∀ i, v (g i) = u (Fin.castLEEmb hd i) := fun i ↦ hf _
  have hinj : Function.Injective g := by
    intro i j hij
    apply (Fin.castLEEmb hd).injective
    apply hlin.injective
    rw [← hg i, ← hg j, hij]
  refine ⟨⟨g, hinj⟩, ?_⟩
  have heq : (fun i ↦ v (g i)) = u ∘ Fin.castLEEmb hd := funext hg
  change LinearIndependent K (fun i ↦ v (g i))
  rw [heq]
  exact hlin.comp _ (Fin.castLEEmb hd).injective

/-- Contract the last two slots after quotienting the first slot by `p`. -/
def quotientContract (p : Submodule K A) (ℓ : (B ⊗[K] C) →ₗ[K] K) :
    (A ⊗[K] (B ⊗[K] C)) →ₗ[K] A ⧸ p :=
  (TensorProduct.rid K (A ⧸ p)).toLinearMap ∘ₗ TensorProduct.map p.mkQ ℓ

theorem quotientContract_pure (p : Submodule K A) (ℓ : (B ⊗[K] C) →ₗ[K] K)
    (x : A) (y : B) (z : C) :
    quotientContract p ℓ (pure x y z) = ℓ (y ⊗ₜ[K] z) • p.mkQ x := by
  simp [quotientContract, pure, TensorProduct.map_tmul]

/-- The first-slot quotient flattening image, expressed as the span of all contractions. -/
def quotientFlatteningRange (p : Submodule K A) (T : A ⊗[K] (B ⊗[K] C)) :
    Submodule K (A ⧸ p) :=
  Submodule.span K (Set.range fun ℓ : (B ⊗[K] C) →ₗ[K] K ↦ quotientContract p ℓ T)

/-- Distributed deletion with the number removed obtained from the first-slot quotient
flattening. No choice of indices in the candidate decomposition is part of the hypotheses. -/
theorem delete_of_quotient_flattening {r d m n : ℕ}
    {pA : Submodule K A} {pB qB : Submodule K B} {pC qC : Submodule K C}
    (a₀ : Fin m → A) (b₀ : Fin m → B) (c₀ : Fin m → C)
    (aₑ : Fin n → A) (bₑ : Fin n → B) (cₑ : Fin n → C)
    (a : Fin r → A) (b : Fin r → B) (c : Fin r → C)
    (h₀ : ∀ i, a₀ i ∈ pA ∧ b₀ i ∈ pB ∧ c₀ i ∈ pC)
    (hB : Disjoint pB qB) (hC : Disjoint pC qC)
    (hₑ : ∀ i, bₑ i ∈ qB ∨ cₑ i ∈ qC)
    (h : (∑ i, pure (K := K) (a i) (b i) (c i)) =
      (∑ i, pure (K := K) (a₀ i) (b₀ i) (c₀ i)) +
      ∑ i, pure (K := K) (aₑ i) (bₑ i) (cₑ i))
    (hd : d ≤ Module.finrank K (quotientFlatteningRange pA
      ((∑ i, pure (K := K) (a₀ i) (b₀ i) (c₀ i)) + ∑ i, pure (K := K) (aₑ i) (bₑ i) (cₑ i)))) :
    ∃ (s : Finset (Fin r)) (fA : A →ₗ[K] A) (fB : B →ₗ[K] B) (fC : C →ₗ[K] C),
      s.card + d = r ∧ (∀ x, fA x ∈ pA) ∧ (∀ x, fB x ∈ pB) ∧ (∀ x, fC x ∈ pC) ∧
      (∑ i ∈ s, pure (K := K) (fA (a i)) (fB (b i)) (fC (c i))) =
        ∑ i, pure (K := K) (a₀ i) (b₀ i) (c₀ i) := by
  let v : Fin r → A ⧸ pA := fun i ↦ pA.mkQ (a i)
  let q := Submodule.span K (Set.range v)
  letI : Module.Finite K q := Module.Finite.span_of_finite K (Set.finite_range v)
  have hle : quotientFlatteningRange pA (∑ i, pure (a i) (b i) (c i)) ≤ q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨ℓ, rfl⟩
    change quotientContract pA ℓ (∑ i, pure (a i) (b i) (c i)) ∈ q
    rw [map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [quotientContract_pure]
    exact q.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [← h] at hd
  have hdim := Cardinal.toNat_le_toNat (Submodule.rank_mono hle) (Module.rank_lt_aleph0 K ↥q)
  obtain ⟨chosen, hchosen⟩ := exists_independent_indices v (hd.trans hdim)
  exact delete_independent a₀ b₀ c₀ aₑ bₑ cₑ a b c chosen h₀ hB hC hₑ hchosen h

#print axioms Rank22.DistributedElimination.exists_projection
#print axioms Rank22.DistributedElimination.disjoint_span_of_quotient_independent
#print axioms Rank22.DistributedElimination.delete_independent
#print axioms Rank22.DistributedElimination.exists_independent_indices
#print axioms Rank22.DistributedElimination.quotientContract_pure
#print axioms Rank22.DistributedElimination.delete_of_quotient_flattening

end Rank22.DistributedElimination
