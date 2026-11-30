import PairSlabIncidence
import RectangularCutAtoms
import ComplementaryRowKernel

/-!
# Saturation and support restrictions for eight plane-resident factors

Surd AI. Lean formalization by GPT-6.2 Astra.
-/

namespace Rank22.SlabSaturation

open PairQuotient RectangularCut PairSlabIncidence

variable (K : Type*) [Field K]

private def slabIndex (omitted : Fin 3) : (Fin 2 × Fin 3) ↪ Leg :=
  ⟨fun ik ↦ (ik.2, omitted.succAbove ik.1), fun _ _ eq ↦
    Prod.ext (omitted.succAboveEmb.injective (congrArg Prod.snd eq)) (congrArg Prod.fst eq)⟩

private def rowSlab (omitted : Fin 3) : Submodule K (PairSpace K) :=
  Submodule.span K (Set.range (mmSlice K ∘ slabIndex omitted))

private theorem rowSlab_finrank (omitted : Fin 3) : Module.finrank K (rowSlab K omitted) = 6 := by
  simpa [rowSlab, Fintype.card_prod] using finrank_span_eq_card
    ((mmSlice_independent K).comp (slabIndex omitted) (slabIndex omitted).injective)

private def readInner (j : Fin 3) : PairSpace K →ₗ[K] (Leg → K) where
  toFun p ki := p (ki.2, j) (j, ki.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def liftInner : (Leg → K) →ₗ[K] PairSpace K where
  toFun c ij jk := if ij.2 = jk.1 then c (jk.2, ij.1) else 0
  map_add' c d := by
    funext ij jk
    by_cases he : ij.2 = jk.1 <;> simp [he]
  map_smul' a c := by
    funext ij jk
    by_cases he : ij.2 = jk.1 <;> simp [he]

private theorem detects_slices (j : Fin 3) :
    mmSliceSpace K ≤ LinearMap.ker ((liftInner K).comp (readInner K j) - LinearMap.id) := by
  rw [mmSliceSpace, Submodule.span_le]
  rintro _ ⟨out, rfl⟩
  apply sub_eq_zero.mpr
  funext ij jk
  by_cases he : ij.2 = jk.1 <;> simp [liftInner, readInner, mmSlice, mmEntry, he]

private theorem rectangle_image_ge_nine {r : ℕ} (atoms : Fin r → Atom K)
    (exactTensor : Decomposition atoms) (omitted : Fin 3) :
    9 ≤ Module.finrank K ((atomPairSpan K atoms).map
      (rectangleProjection K (oneRow omitted) (Function.Embedding.refl (Fin 3)))) := by
  let projection := rectangleProjection K (oneRow omitted) (Function.Embedding.refl (Fin 3))
  let u : Fin r → Matrix (Fin 1) (Fin 3) K := fun t _ j ↦ (atoms t).left omitted j
  let v : Fin r → Matrix (Fin 3) (Fin 3) K := fun t ↦ (atoms t).middle
  have hmap : (atomPairSpan K atoms).map projection =
      Submodule.span K (Set.range fun t ↦ pairVector K (u t) (v t)) := by
    rw [atomPairSpan, Submodule.map_span, ← Set.range_comp]
    rfl
  have hspan : rectSliceSpace K 1 3 ≤ (atomPairSpan K atoms).map projection := by
    rw [rectSliceSpace, Submodule.span_le]
    rintro _ ⟨out, rfl⟩
    refine Submodule.mem_map.mpr ⟨mmSlice K (out.1, omitted), ?_, ?_⟩
    · exact mmSliceSpace_le_atomPair_span K atoms exactTensor (Submodule.subset_span ⟨_, rfl⟩)
    · funext ij jk
      have hs : ij.1 = out.2 := Subsingleton.elim _ _
      simp [projection, rectangleProjection, mmSlice, mmEntry, rectSlice, oneRow, hs]
  rw [hmap]
  exact rect_rank_le_pair_span K (row_rank_ge_nine K) u v (hmap ▸ hspan)

/-- In an exact length-`r` formula with independent input pairs, the number of
selected left factors in a fixed physical 2×2 rectangle is at most `r - 15`. -/
theorem two_by_two_residents_length_ge {r k : ℕ} (atoms : Fin r → Atom K)
    (exactTensor : Decomposition atoms) (selected : Fin k ↪ Fin r)
    (independent : LinearIndependent K fun t ↦ atomPair K (atoms t))
    (rowHole innerHole : Fin 3)
    (holeRow : ∀ t j, (atoms (selected t)).left rowHole j = 0)
    (holeInner : ∀ t i, (atoms (selected t)).left i innerHole = 0) : 15 + k ≤ r := by
  let pairs := fun t ↦ atomPair K (atoms t)
  let D := rowSlab K rowHole
  let projection := rectangleProjection K (oneRow rowHole) (Function.Embedding.refl (Fin 3))
  have hD : D ≤ mmSliceSpace K := by
    rw [show D = rowSlab K rowHole from rfl, rowSlab, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨slabIndex rowHole i, rfl⟩
  have hzeroD : D ≤ LinearMap.ker projection := by
    rw [show D = rowSlab K rowHole from rfl, rowSlab, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change projection (mmSlice K (slabIndex rowHole i)) = 0
    funext ij jk
    have hne : rowHole ≠ rowHole.succAbove i.1 := (Fin.succAbove_ne rowHole i.1).symm
    simp [projection, rectangleProjection, mmSlice, mmEntry, slabIndex, oneRow, hne]
  have hzeroP (t : Fin k) : projection (pairs (selected t)) = 0 := by
    funext ij jk
    simp [pairs, projection, rectangleProjection, oneRow, atomPair, holeRow]
  let G := Submodule.span K (Set.range (pairs ∘ selected))
  have hG : G ≤ LinearMap.ker (readInner K innerHole) := by
    rw [show G = Submodule.span K (Set.range (pairs ∘ selected)) from rfl, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change readInner K innerHole (pairs (selected i)) = 0
    funext ij
    simp [readInner, pairs, atomPair, holeInner]
  have hbot : (G ⊓ D : Submodule K (PairSpace K)) = ⊥ := by
    apply bot_unique
    intro x hx
    have hg : readInner K innerHole x = 0 := hG hx.1
    have hd := detects_slices K innerHole (hD hx.2)
    change liftInner K (readInner K innerHole x) - x = 0 at hd
    rw [hg, map_zero, zero_sub, neg_eq_zero] at hd
    simpa using hd
  have budget := independent_pair_overlap_budget pairs projection selected D independent
    (hD.trans (mmSliceSpace_le_atomPair_span K atoms exactTensor)) hzeroD hzeroP
    (rectangle_image_ge_nine K atoms exactTensor rowHole)
  change 9 + k + Module.finrank K (rowSlab K rowHole) ≤
      r + Module.finrank K (G ⊓ D : Submodule K (PairSpace K)) at budget
  rw [hbot, finrank_bot, rowSlab_finrank] at budget
  omega

/-- Exactly eight residents and a local rank-nine bound on three-dimensional
intersections force a two-dimensional intersection and a saturated kernel. -/
theorem eight_resident_dimensions {r d planeKernel outerImage : ℕ} (short : r ≤ 21)
    (overlap : 9 + 8 + 6 ≤ r + d) (localRank : 3 ≤ d → 9 ≤ 8)
    (reserved : 8 + 6 ≤ planeKernel + d) (rangeBound : 9 ≤ outerImage)
    (rankNullity : planeKernel + outerImage = r) :
    d = 2 ∧ planeKernel = 12 ∧ outerImage = 9 := by omega

/-- If the projected contribution vanishes after a contraction whose term
weights are nonzero, the two factor spans consume disjoint rank budgets. -/
theorem weighted_leakage_rank_budget {n a b : ℕ} (U : Matrix (Fin a) (Fin n) K)
    (V : Matrix (Fin n) (Fin b) K) (weights : Fin n → K) (nonzero : ∀ i, weights i ≠ 0)
    (cancel : U * Matrix.diagonal weights * V = 0) : U.rank + V.rank ≤ n := by
  let A := U * Matrix.diagonal weights
  have hunit : IsUnit (Matrix.diagonal weights).det := by
    rw [Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ nonzero i)
  have ha : A.rank = U.rank := Matrix.rank_mul_eq_left_of_isUnit_det _ _ hunit
  have hc : A.mulVecLin.comp V.mulVecLin = 0 := by
    rw [← Matrix.mulVecLin_mul, show A * V = 0 from cancel]
    simp
  have hsub : LinearMap.range V.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨v,rfl⟩
    have he := congrArg (fun f : (Fin b → K) →ₗ[K] (Fin a → K) ↦ f v) hc
    exact he
  have he := A.mulVecLin.finrank_range_add_finrank_ker
  have hr := Submodule.finrank_mono hsub
  change V.rank ≤ Module.finrank K (LinearMap.ker A.mulVecLin) at hr
  change A.rank + Module.finrank K (LinearMap.ker A.mulVecLin) = _ at he
  rw [ha, Module.finrank_pi_fintype] at he
  simp at he
  omega

section Grouped

open ComplementaryRowKernel

variable {I E B : Type*} [AddCommGroup E] [Module K E]
variable [AddCommGroup B] [Module K B] [Module.Finite K B]

private abbrev ColumnPairs := Matrix (Fin 2 × Fin 3) (Fin 3) K

private def rowIdentity (out : Fin 2) : ColumnPairs K :=
  fun ij k ↦ if ij.1 = out ∧ ij.2 = k then 1 else 0

/-- Once the saturated one-row grouping is available, a two-dimensional
kernel image cannot consist of the two row identities. The group counts,
right-factor dimensions, and span of projected atoms are explicit inputs. -/
theorem no_pure_grouping_of_two_row_image
    (N : Submodule K E) (pieces : I → Submodule K E) (sumPieces : (⨆ a, pieces a) = N)
    (G : I → Submodule K B) (dimensions : ∀ a, Module.finrank K (G a) ≤ 3)
    (column : B →ₗ[K] (Fin 3 → K)) (beta : E →ₗ[K] ColumnPairs K)
    (rankBeta : Module.finrank K (N.map beta) = 2)
    (onto_if_active : ∀ a, (pieces a).map beta ≠ ⊥ →
      Function.Surjective (column.comp (G a).subtype))
    (opposite : ∀ a b, a ≠ b → Module.finrank K (G b) = 3 →
      ¬ Function.Surjective (column.comp (G a).subtype))
    (inj_if_full : ∀ a, Function.Injective (column.comp (G a).subtype) →
      Function.Injective (beta.domRestrict (pieces a)))
    (counts : I → ℕ) (group_formula : ∀ a, counts a =
      Module.finrank K (G a) + Module.finrank K (pieces a))
    (u : ∀ a, Fin (counts a) → Fin 2 × Fin 3 → K)
    (v : ∀ a, Fin (counts a) → Fin 3 → K)
    (group_span : ∀ a, (pieces a).map beta ≤ Submodule.span K
      (Set.range fun s ↦ (fun ij k ↦ u a s ij * v a s k : ColumnPairs K)))
    (identities : ∀ out, rowIdentity K out ∈ N.map beta) : False := by
  classical
  have dimV : Module.finrank K (Fin 3 → K) = 3 := by simp
  obtain ⟨a, ha, himage⟩ := five_atom_group_after_projection N pieces sumPieces G
    (fun i ↦ dimV.symm ▸ dimensions i) column beta dimV rankBeta onto_if_active
    (fun i j ne h ↦ opposite i j ne (h.trans dimV)) inj_if_full counts group_formula
  let pairs : Fin (counts a) → ColumnPairs K := fun s ij k ↦ u a s ij * v a s k
  have hw (out : Fin 2) : ∃ w : Fin (counts a) → K, (∑ s, w s • pairs s) = rowIdentity K out :=
    (Submodule.mem_span_range_iff_exists_fun K).mp (group_span a (himage.symm ▸ identities out))
  choose w hw using hw
  have hlower := two_row_identity_needs_six (u a) (v a) (fun s out ↦ w out s) (by
    intro i j k out
    have hx := congrArg (fun M : ColumnPairs K ↦ M (i,j) k) (hw out)
    simpa [rowIdentity, Matrix.sum_apply, Matrix.smul_apply, pairs, mul_comm, mul_left_comm,
      mul_assoc] using hx)
  omega

end Grouped

end Rank22.SlabSaturation

#print axioms Rank22.SlabSaturation.two_by_two_residents_length_ge
#print axioms Rank22.SlabSaturation.eight_resident_dimensions
#print axioms Rank22.SlabSaturation.weighted_leakage_rank_budget
#print axioms Rank22.SlabSaturation.no_pure_grouping_of_two_row_image
