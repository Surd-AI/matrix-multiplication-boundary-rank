import RectangularCutAtoms

/-!
# Geometry of an output slice with four products

Surd AI. Lean formalization by GPT-6.2 Astra.
-/

namespace Rank22.FourSlice

section Linear

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]

private theorem section_eval {A : V →ₗ[K] W} {B : W →ₗ[K] V}
    (h : A.comp B = LinearMap.id) (x : W) : A (B x) = x :=
  congrArg (fun f : W →ₗ[K] W ↦ f x) h

theorem section_kernel_dim_one [Module.Finite K V]
    (A : V →ₗ[K] W) (B : W →ₗ[K] V) (h : A.comp B = LinearMap.id)
    (hV : Module.finrank K V = 4) (hW : Module.finrank K W = 3) :
    Module.finrank K (LinearMap.ker A) = 1 := by
  have hsurj : Function.Surjective A := fun x ↦ ⟨B x, section_eval h x⟩
  have hr := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hV, hW] at hr
  omega

private theorem span_one_eq {D : Submodule K V} [Module.Finite K D]
    (dim : Module.finrank K D = 1) {y : V} (hy : y ∈ D) (hn : y ≠ 0) :
    Submodule.span K {y} = D :=
  Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy))
    ((finrank_span_singleton hn).trans dim.symm)

theorem vectors_in_one_line {J : Type*} {D : Submodule K V} [Module.Finite K D]
    (dim : Module.finrank K D = 1) (y : J → V) (hy : ∀ j, y j ∈ D) :
    ∃ (p : V) (c : J → K), ∀ j, y j = c j • p := by
  classical
  by_cases hzero : ∀ j, y j = 0
  · exact ⟨0, 0, fun j ↦ by simp [hzero j]⟩
  · push Not at hzero
    obtain ⟨j, hj⟩ := hzero
    have hp := span_one_eq dim (hy j) hj
    have ex (t : J) : ∃ a : K, a • y j = y t :=
      Submodule.mem_span_singleton.mp (hp.symm ▸ hy t)
    choose c hc using ex
    exact ⟨y j, c, fun t ↦ (hc t).symm⟩

/-- Functionals annihilating the image of a section and vectors in its
one-dimensional complementary kernel cannot both be nonzero if all their
pairings vanish. -/
theorem or_zero_of_codim_one_section [Module.Finite K V] {I J : Type*}
    (A : V →ₗ[K] W) (B : W →ₗ[K] V) (h : A.comp B = LinearMap.id)
    (dim : Module.finrank K (LinearMap.ker A) = 1)
    (x : I → V →ₗ[K] K) (y : J → V)
    (hx : ∀ i, (x i).comp B = 0) (hy : ∀ j, y j ∈ LinearMap.ker A)
    (cross : ∀ i j, x i (y j) = 0) :
    (∀ i, x i = 0) ∨ (∀ j, y j = 0) := by
  classical
  by_cases hall : ∀ j, y j = 0
  · exact Or.inr hall
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    refine Or.inl fun i ↦ LinearMap.ext fun v ↦ ?_
    have hres : v - B (A v) ∈ LinearMap.ker A := by
      change A (v - B (A v)) = 0
      rw [map_sub, section_eval h, sub_self]
    have he := span_one_eq dim (hy j) hj
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (he.symm ▸ hres)
    have hvan : x i (v - B (A v)) = 0 := by rw [← hc, map_smul, cross, smul_zero]
    have hsec : x i (B (A v)) = 0 :=
      congrArg (fun f : W →ₗ[K] K ↦ f (A v)) (hx i)
    simpa [map_sub, hsec] using hvan

end Linear

section Slice

open Matrix
open SimpleSliceSupport

variable {K S : Type*} [Field K] [Fintype S]

private def dotForm (z : S → K) : (S → K) →ₗ[K] K where
  toFun x := z ⬝ᵥ x
  map_add' x y := by simp [dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [dotProduct, mul_left_comm, ← Finset.mul_sum]

/-- A four-product realization of one elementary cell is supported on its
row in every left factor, or on its column in every right factor. The leaked
right coordinates, viewed across the four terms, lie on a single line. -/
theorem four_slice_geometry {a b : S → M3 K} {i₀ k₀ : Fin 3} (hcard : Fintype.card S = 4)
    (h : IsElementarySlice a b i₀ k₀) :
    ((∀ s i j, i ≠ i₀ → a s i j = 0) ∨ (∀ s j k, k ≠ k₀ → b s j k = 0)) ∧
    (∃ (p : S → K) (c : {q : Fin 3 × Fin 3 // q.2 ≠ k₀} → K),
      ∀ (q : {q : Fin 3 × Fin 3 // q.2 ≠ k₀}) s, b s q.val.1 q.val.2 = c q * p s) := by
  classical
  let U := centerLeft a i₀
  let V := centerRight b k₀
  let A := U.mulVecLin
  let B := V.mulVecLin
  have hAB : A.comp B = LinearMap.id := by
    apply LinearMap.ext
    intro v
    funext i
    change (U *ᵥ (V *ᵥ v)) i = v i
    have hUV : U * V = 1 := center_product h
    rw [Matrix.mulVec_mulVec, hUV, Matrix.one_mulVec]
  have dim : Module.finrank K (LinearMap.ker A) = 1 := by
    apply section_kernel_dim_one A B hAB
    · simp [hcard]
    · simp
  let x (p : {p : Fin 3 × Fin 3 // p.1 ≠ i₀}) := dotForm (fun t ↦ a t p.val.1 p.val.2)
  let y (q : {q : Fin 3 × Fin 3 // q.2 ≠ k₀}) : S → K := fun t ↦ b t q.val.1 q.val.2
  have hx (p : {p : Fin 3 × Fin 3 // p.1 ≠ i₀}) : (x p).comp B = 0 := by
    apply LinearMap.ext
    intro z
    change (fun t ↦ a t p.val.1 p.val.2) ⬝ᵥ (V *ᵥ z) = 0
    rw [Matrix.dotProduct_mulVec]
    have hz : (fun t ↦ a t p.val.1 p.val.2) ᵥ* V = 0 := by
      funext j
      simpa [V, centerRight, Matrix.vecMul, dotProduct, p.property] using
        h p.val.1 p.val.2 j k₀
    simp [hz]
  have hy (q : {q : Fin 3 × Fin 3 // q.2 ≠ k₀}) : y q ∈ LinearMap.ker A := by
    change U *ᵥ (y q) = 0
    funext j
    simpa [U, y, centerLeft, Matrix.mulVec, dotProduct, q.property] using h i₀ j q.val.1 q.val.2
  have hcross (p : {p : Fin 3 × Fin 3 // p.1 ≠ i₀}) (q : {q : Fin 3 × Fin 3 // q.2 ≠ k₀}) :
      x p (y q) = 0 := by
    simpa [x, y, dotForm, dotProduct, p.property] using h p.val.1 p.val.2 q.val.1 q.val.2
  constructor
  · rcases or_zero_of_codim_one_section A B hAB dim x y hx hy hcross with hl | hr
    · refine Or.inl fun s i j hi ↦ ?_
      have hs := congrArg (fun f : (S → K) →ₗ[K] K ↦ f (Pi.single s 1)) (hl ⟨(i, j), hi⟩)
      simpa [x, dotForm, dotProduct, Pi.single_apply, Finset.sum_ite_eq', eq_comm] using hs
    · exact Or.inr fun s j k hk ↦ congrFun (hr ⟨(j, k), hk⟩) s
  · obtain ⟨p, c, hp⟩ := vectors_in_one_line dim y hy
    exact ⟨p, c, fun q s ↦ congrFun (hp q) s⟩

/-- The exact output weights are nonzero, so absorbing them into the left
factors preserves the support conclusion. -/
theorem four_slice_weighted {a b : S → M3 K} {i₀ k₀ : Fin 3}
    (hcard : Fintype.card S = 4) (w : S → K) (hw : ∀ s, w s ≠ 0)
    (h : IsElementarySlice (fun s i j ↦ w s * a s i j) b i₀ k₀) :
    ((∀ s i j, i ≠ i₀ → a s i j = 0) ∨ (∀ s j k, k ≠ k₀ → b s j k = 0)) ∧
    (∃ (p : S → K) (c : {q : Fin 3 × Fin 3 // q.2 ≠ k₀} → K),
      ∀ (q : {q : Fin 3 × Fin 3 // q.2 ≠ k₀}) s, b s q.val.1 q.val.2 = c q * p s) := by
  obtain ⟨hside, hline⟩ := four_slice_geometry hcard h
  refine ⟨?_, hline⟩
  rcases hside with hs | hs
  · exact Or.inl fun s i j hi ↦ (mul_eq_zero.mp (hs s i j hi)).resolve_left (hw s)
  · exact Or.inr hs

end Slice

section Actual

open PairQuotient RectangularCut

variable {K : Type*} [Field K]

/-- Coefficient version of the four-product support and leakage condition for
an actual exact 3×3 matrix multiplication decomposition. The off-row left
matrix and the off-column right matrix each have rank at most one. -/
theorem four_output_geometry {r : ℕ} (atoms : Fin r → Atom K) (hexact : Decomposition atoms)
    (out : Cell) (hf : (activeAtoms K atoms out).card = 4) :
    ((∀ t ∈ activeAtoms K atoms out, ∀ i j, i ≠ out.1 → (atoms t).left i j = 0) ∨
     (∀ t ∈ activeAtoms K atoms out, ∀ j k, k ≠ out.2 → (atoms t).middle j k = 0)) ∧
    (∃ (p : activeAtoms K atoms out → K) (c : {q : Fin 3 × Fin 3 // q.1 ≠ out.1} → K),
      ∀ (q : {q : Fin 3 × Fin 3 // q.1 ≠ out.1}) (s : activeAtoms K atoms out),
        (atoms s).left q.val.1 q.val.2 = c q * p s) ∧
    (∃ (p : activeAtoms K atoms out → K) (c : {q : Fin 3 × Fin 3 // q.2 ≠ out.2} → K),
      ∀ (q : {q : Fin 3 × Fin 3 // q.2 ≠ out.2}) (s : activeAtoms K atoms out),
        (atoms s).middle q.val.1 q.val.2 = c q * p s) := by
  classical
  let active := activeAtoms K atoms out
  let a : active → M3 K := fun t ↦ (atoms t).left
  let b : active → M3 K := fun t ↦ (atoms t).middle
  let w : active → K := fun t ↦ (atoms t).right out.2 out.1
  have hmem (t : Fin r) : t ∈ active ↔ (atoms t).right out.2 out.1 ≠ 0 := by
    simp [active, activeAtoms]
  have hw (t : active) : w t ≠ 0 := (hmem t).mp t.property
  have helem : SimpleSliceSupport.IsElementarySlice (fun t i j ↦ w t * a t i j) b out.1 out.2 := by
    intro i j j' k
    let f (t : Fin r) := (atoms t).right out.2 out.1 * (atoms t).left i j * (atoms t).middle j' k
    change (∑ t : active, f t) = _
    rw [Finset.sum_coe_sort active f]
    have hsum : (∑ t ∈ active, f t) = ∑ t, f t :=
      Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ by
        have hz : (atoms t).right out.2 out.1 = 0 := by
          by_contra hn
          exact ht ((hmem t).mpr hn)
        simp [f, hz]
    rw [hsum]
    simpa [f, Rank22.entry, mmEntry, mul_left_comm, mul_comm, mul_assoc, and_left_comm, and_comm]
      using hexact i j j' k out.2 out.1
  have hcard : Fintype.card active = 4 := by simpa [active] using hf
  obtain ⟨hside, hright⟩ := four_slice_weighted hcard w hw helem
  have helemRev : SimpleSliceSupport.IsElementarySlice
      (fun t i j ↦ w t * b t j i) (fun t j k ↦ a t k j) out.2 out.1 := by
    intro i j j' k
    simpa [mul_left_comm, mul_comm, mul_assoc, and_left_comm, and_comm, and_assoc, eq_comm] using
      helem k j' j i
  obtain ⟨_, p, c, hleft⟩ := four_slice_weighted hcard w hw helemRev
  refine ⟨?_, ⟨p, fun q ↦ c ⟨(q.val.2, q.val.1), q.property⟩, ?_⟩, hright⟩
  · rcases hside with hl | hr
    · exact Or.inl fun t ht ↦ hl ⟨t, ht⟩
    · exact Or.inr fun t ht ↦ hr ⟨t, ht⟩
  · exact fun q s ↦ hleft ⟨(q.val.2, q.val.1), q.property⟩ s

end Actual

end Rank22.FourSlice

#print axioms Rank22.FourSlice.or_zero_of_codim_one_section
#print axioms Rank22.FourSlice.four_slice_geometry
#print axioms Rank22.FourSlice.four_slice_weighted
#print axioms Rank22.FourSlice.four_output_geometry
