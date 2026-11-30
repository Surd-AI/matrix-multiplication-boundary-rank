import PairQuotient

/-!
# A rectangular projection bound

Surd AI. Lean formalization by GPT-6.2 Astra.
-/

namespace Rank22.RectangularCut

open PairQuotient (Leg)

section Projection

variable {K E V : Type*} [Field K]
variable [AddCommGroup E] [Module K E] [AddCommGroup V] [Module K V]

/-- A projection accounts for its image rank in addition to any independent
specified vectors of the generator span in its kernel. -/
theorem length_ge_image_add_kernel {n h ell : ℕ}
    (pairs : Fin n → E) (projection : E →ₗ[K] V)
    (outside : Fin h → E) (hindependent : LinearIndependent K outside)
    (hincluded : ∀ i, outside i ∈ Submodule.span K (Set.range pairs))
    (hkilled : ∀ i, projection (outside i) = 0)
    (himage : ell ≤ Module.finrank K ((Submodule.span K (Set.range pairs)).map projection)) :
    ell + h ≤ n := by
  classical
  let P := Submodule.span K (Set.range pairs)
  letI : Module.Finite K P := Module.Finite.span_of_finite K (Set.finite_range pairs)
  let f := projection.comp P.subtype
  let insideP : Fin h → P := fun i ↦ ⟨outside i, hincluded i⟩
  have hi : LinearIndependent K insideP :=
    LinearIndependent.of_comp P.subtype hindependent
  have hk : Submodule.span K (Set.range insideP) ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hkilled i
  have hdimKer : h ≤ Module.finrank K (LinearMap.ker f) := by
    simpa [finrank_span_eq_card hi] using (Submodule.finrank_mono hk)
  have hdimRange : LinearMap.range f = P.map projection := by
    change LinearMap.range (projection.comp P.subtype) = _
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [← hdimRange] at himage
  have hP : Module.finrank K P ≤ n := by simpa [P] using (finrank_range_le_card (R := K) pairs)
  calc
    ell + h ≤ Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.ker f) :=
      Nat.add_le_add himage hdimKer
    _ = Module.finrank K P := f.finrank_range_add_finrank_ker
    _ ≤ n := hP

/-- A coordinate-resolved family of outside subspaces contributes the sum of
its dimensions in the projection kernel. Each resolving map is injective
on its own subspace and vanishes on every other one. -/
theorem length_ge_image_add_block_dims {ι : Type*} [Fintype ι] {n ell : ℕ}
    (pairs : Fin n → E) (projection : E →ₗ[K] V)
    (D : ι → Submodule K E) [∀ i, Module.Finite K (D i)]
    {W : Type*} [AddCommGroup W] [Module K W] (read : ι → E →ₗ[K] W)
    (hincluded : ∀ i, D i ≤ Submodule.span K (Set.range pairs))
    (hkilled : ∀ i, D i ≤ LinearMap.ker projection)
    (separate : ∀ i j, i ≠ j → D j ≤ LinearMap.ker (read i))
    (hread : ∀ i, Function.Injective ((read i).comp (D i).subtype))
    (himage : ell ≤ Module.finrank K ((Submodule.span K (Set.range pairs)).map projection)) :
    ell + (∑ i, Module.finrank K (D i)) ≤ n := by
  classical
  let S : ((i : ι) → D i) →ₗ[K] E := ∑ i, (D i).subtype.comp (LinearMap.proj i)
  have hS (x : (i : ι) → D i) : S x = ∑ i, (x i : E) := by
    simp [S]
  have hreadS (i : ι) (x : (j : ι) → D j) : read i (S x) = read i (x i : E) := by
    rw [hS, map_sum]
    exact Finset.sum_eq_single i (fun j _ hji ↦ separate i j hji.symm (x j).property) (by simp)
  have hSinj : Function.Injective S := by
    intro x y hxy
    funext i
    apply hread i
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, hreadS] using congrArg (read i) hxy
  let basis := Module.finBasis K ((i : ι) → D i)
  have hlin := basis.linearIndependent.map' S (LinearMap.ker_eq_bot.mpr hSinj)
  have hspan (i : Fin (Module.finrank K ((j : ι) → D j))) :
      S (basis i) ∈ Submodule.span K (Set.range pairs) := by
    rw [hS]
    exact Submodule.sum_mem _ fun j _ ↦ hincluded j (basis i j).property
  have hzero (i : Fin (Module.finrank K ((j : ι) → D j))) : projection (S (basis i)) = 0 := by
    rw [hS, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ hkilled j (basis i j).property
  simpa only [Module.finrank_pi_fintype] using
    length_ge_image_add_kernel pairs projection (S ∘ basis) hlin hspan hzero himage

/-- The count after removing three exclusive products at each of `removed`
output cells and reserving an `area`-cell rectangular image. -/
theorem rectangular_count {r h ell area removed : ℕ} (harea : h + removed + area = 9)
    (hkeep : ell + h + 3 * removed ≤ r) :
    ell + (9 - area) + 2 * removed ≤ r := by omega

end Projection

section RectangularTensor

variable (K : Type*) [Field K]

abbrev RectPairSpace (a b : ℕ) := Matrix (Fin a × Fin 3) (Fin 3 × Fin b) K

def pairVector {a b : ℕ} (u : Matrix (Fin a) (Fin 3) K) (v : Matrix (Fin 3) (Fin b) K) :
    RectPairSpace K a b :=
  fun ij jk ↦ u ij.1 ij.2 * v jk.1 jk.2

def rectSlice {a b : ℕ} (out : Fin b × Fin a) : RectPairSpace K a b :=
  fun ij jk ↦ if ij.2 = jk.1 ∧ jk.2 = out.1 ∧ ij.1 = out.2 then 1 else 0

def rectSliceSpace (a b : ℕ) : Submodule K (RectPairSpace K a b) :=
  Submodule.span K (Set.range (rectSlice K))

/-- A length lower bound for the exact ordered multiplication tensor
`⟨a,3,b⟩` in trace coordinates. -/
def RectRankGe (a b ell : ℕ) : Prop :=
  ∀ (n : ℕ) (u : Fin n → Matrix (Fin a) (Fin 3) K)
    (v : Fin n → Matrix (Fin 3) (Fin b) K) (w : Fin n → Matrix (Fin b) (Fin a) K),
      (∀ i j j' k k' i', (∑ t, u t i j * v t j' k * w t k' i') =
        if j = j' ∧ k = k' ∧ i = i' then 1 else 0) →
      ell ≤ n

/-- The middle flattening of the 1×3-by-3×3 tensor has all nine coordinate
vectors in the span of its middle factors. -/
theorem row_rank_ge_nine : RectRankGe K 1 3 9 := by
  classical
  intro n u v w exactTensor
  let vectors : Fin n → Leg → K := fun t ij ↦ v t ij.1 ij.2
  let P := Submodule.span K (Set.range vectors)
  have inside (ij : Leg) : (Pi.basisFun K Leg) ij ∈ P := by
    have hrep : (∑ t, (u t 0 ij.1 * w t ij.2 0) • vectors t) = (Pi.basisFun K Leg) ij := by
      funext jk
      have hc := exactTensor 0 ij.1 jk.1 jk.2 ij.2 0
      have he : (if ij.1 = jk.1 ∧ jk.2 = ij.2 ∧ (0 : Fin 1) = 0 then (1 : K) else 0) =
          (Pi.basisFun K Leg) ij jk := by
        by_cases hj : jk = ij
        · subst jk
          simp
        · have h : ¬ (ij.1 = jk.1 ∧ jk.2 = ij.2) := fun e ↦ hj (Prod.ext e.1.symm e.2)
          simp [h, Pi.single_eq_of_ne hj]
      rw [← he]
      simpa [vectors, Finset.sum_apply, mul_left_comm, mul_comm, mul_assoc] using hc
    rw [← hrep]
    exact Submodule.sum_mem _ fun t _ ↦ P.smul_mem _ (Submodule.subset_span ⟨t, rfl⟩)
  have hP : P = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun K Leg).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact inside i
  have hf := finrank_range_le_card (R := K) vectors
  rw [Fintype.card_fin] at hf
  change Module.finrank K P ≤ n at hf
  rw [hP, finrank_top, Module.finrank_pi] at hf
  simpa [Fintype.card_prod] using hf

/-- The span of pair vectors cannot have smaller dimension than the tensor
rank when it contains the target slices. A basis chosen from the pair
generators gives an actual rectangular decomposition. -/
theorem rect_rank_le_pair_span {a b ell n : ℕ} (lower : RectRankGe K a b ell)
    (u : Fin n → Matrix (Fin a) (Fin 3) K) (v : Fin n → Matrix (Fin 3) (Fin b) K)
    (hspan : rectSliceSpace K a b ≤ Submodule.span K (Set.range fun t ↦ pairVector K (u t) (v t))) :
    ell ≤ Module.finrank K (Submodule.span K (Set.range fun t ↦ pairVector K (u t) (v t))) := by
  classical
  let p := fun t ↦ pairVector K (u t) (v t)
  letI := Module.Finite.span_of_finite K (Set.finite_range p)
  obtain ⟨basis, fromPairs, spans, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range p)
  choose index hindex using fromPairs
  have included (out : Fin b × Fin a) : rectSlice K out ∈ Submodule.span K (Set.range basis) := by
    rw [spans]
    exact hspan (Submodule.subset_span ⟨out, rfl⟩)
  choose coefficient hcoef using
    fun out ↦ (Submodule.mem_span_range_iff_exists_fun K).mp (included out)
  apply lower _ (u ∘ index) (v ∘ index) (fun s k i ↦ coefficient (k, i) s)
  intro i j j' k k' i'
  have h := congrArg (fun x : RectPairSpace K a b ↦ x (i, j) (j', k)) (hcoef (k', i'))
  have hb (s) : basis s = pairVector K (u (index s)) (v (index s)) := (hindex s).symm
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hb, pairVector, rectSlice] at h
  simpa only [Function.comp_apply, mul_comm (coefficient (k', i') _)] using h

/-- The projected rectangular slice space and the undeleted outside slices
give the final length bound after locally exclusive products have been removed. -/
theorem length_ge_of_cut {E : Type*} [AddCommGroup E] [Module K E]
    {a b ell n r h removed : ℕ} (lower : RectRankGe K a b ell)
    (pairs : Fin n → E) (projection : E →ₗ[K] RectPairSpace K a b)
    (u : Fin n → Matrix (Fin a) (Fin 3) K) (v : Fin n → Matrix (Fin 3) (Fin b) K)
    (hproj : ∀ t, projection (pairs t) = pairVector K (u t) (v t))
    (hspan : rectSliceSpace K a b ≤ (Submodule.span K (Set.range pairs)).map projection)
    (outside : Fin h → E) (hindependent : LinearIndependent K outside)
    (hincluded : ∀ i, outside i ∈ Submodule.span K (Set.range pairs))
    (hkilled : ∀ i, projection (outside i) = 0)
    (hremoved : n + 3 * removed = r) (harea : h + removed + a * b = 9) :
    ell + (9 - a * b) + 2 * removed ≤ r := by
  have himage : (Submodule.span K (Set.range pairs)).map projection =
      Submodule.span K (Set.range fun t ↦ pairVector K (u t) (v t)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact congrArg (fun f ↦ Submodule.span K (Set.range f)) (funext hproj)
  have hlower := rect_rank_le_pair_span K lower u v (himage ▸ hspan)
  rw [← himage] at hlower
  have hlength := length_ge_image_add_kernel pairs projection outside hindependent hincluded hkilled hlower
  apply rectangular_count harea
  omega

end RectangularTensor

section Counting

abbrev Cell := Fin 3 × Fin 3

/-- Omitting one row and one column leaves the 2×2 rectangle. -/
def outsideTwoByTwo (omitted : Cell) (simple : Finset Cell) : Finset Cell :=
  simple.filter fun cell ↦ cell.1 = omitted.1 ∨ cell.2 = omitted.2

def outsideRow (row : Fin 3) (simple : Finset Cell) : Finset Cell :=
  simple.filter fun cell ↦ cell.1 ≠ row

set_option maxRecDepth 50000 in
theorem four_simple_choose_two_by_two :
    ∀ simple : Finset Cell, 4 ≤ simple.card →
      ∃ omitted : Cell, 3 ≤ (outsideTwoByTwo omitted simple).card := by decide

set_option maxRecDepth 50000 in
theorem five_simple_choose_row :
    ∀ simple : Finset Cell, 5 ≤ simple.card →
      ∃ row : Fin 3, 4 ≤ (outsideRow row simple).card := by decide

set_option maxRecDepth 50000 in
theorem three_nonpermutation_choose_two_by_two :
    ∀ simple : Finset Cell, simple.card = 3 →
      ((simple.image Prod.fst).card < 3 ∨ (simple.image Prod.snd).card < 3) →
      ∃ omitted : Cell, 3 ≤ (outsideTwoByTwo omitted simple).card := by decide

/-- The numerical consequence of applying the cut inequality to each 2×2
rectangle with the rectangular lower bound eleven. -/
theorem length_ge22_of_four_simple {r : ℕ} (simple : Finset Cell) (hs : 4 ≤ simple.card)
    (cuts : ∀ omitted, 11 + (9 - 2 * 2) + 2 * (outsideTwoByTwo omitted simple).card ≤ r) :
    22 ≤ r := by
  obtain ⟨omitted, hu⟩ := four_simple_choose_two_by_two simple hs
  have := cuts omitted
  omega

theorem length_ge22_of_three_nonpermutation {r : ℕ} (simple : Finset Cell) (hs : simple.card = 3)
    (hn : (simple.image Prod.fst).card < 3 ∨ (simple.image Prod.snd).card < 3)
    (cuts : ∀ omitted, 11 + (9 - 2 * 2) + 2 * (outsideTwoByTwo omitted simple).card ≤ r) :
    22 ≤ r := by
  obtain ⟨omitted, hu⟩ := three_nonpermutation_choose_two_by_two simple hs hn
  have := cuts omitted
  omega

/-- The numerical consequence of applying the cut inequality to each row
with the rectangular lower bound nine. -/
theorem length_ge23_of_five_simple {r : ℕ} (simple : Finset Cell) (hs : 5 ≤ simple.card)
    (cuts : ∀ row, 9 + (9 - 1 * 3) + 2 * (outsideRow row simple).card ≤ r) :
    23 ≤ r := by
  obtain ⟨row, hu⟩ := five_simple_choose_row simple hs
  have := cuts row
  omega

end Counting

end Rank22.RectangularCut

#print axioms Rank22.RectangularCut.length_ge_image_add_kernel
#print axioms Rank22.RectangularCut.length_ge_image_add_block_dims
#print axioms Rank22.RectangularCut.rect_rank_le_pair_span
#print axioms Rank22.RectangularCut.row_rank_ge_nine
#print axioms Rank22.RectangularCut.length_ge_of_cut
#print axioms Rank22.RectangularCut.length_ge22_of_four_simple
#print axioms Rank22.RectangularCut.length_ge22_of_three_nonpermutation
#print axioms Rank22.RectangularCut.length_ge23_of_five_simple
