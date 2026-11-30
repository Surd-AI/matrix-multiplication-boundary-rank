import FourSlice

/-! Surd AI. Finite combinatorics of six oppositely oriented four-product cells. -/

namespace Rank22.FourSlice

open RectangularCut

private theorem two_others :
    ∀ t : Fin 3, ∃ i j : Fin 3, i ≠ j ∧ i ≠ t ∧ j ≠ t := by decide

private theorem third_value :
    ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide

private theorem third_unique :
    ∀ a b i j : Fin 3, a ≠ b → i ≠ a → i ≠ b → j ≠ a → j ≠ b → i = j := by decide

/-- Here `rowMark i` is the column of the row-oriented mark in row `i`,
and `colMark k` is the row of the column-oriented mark in column `k`.
The two exclusivity conditions distinguish the marks and forbid two remote
opposite orientations on either side of a marked cell. They force two
disjoint permutations and a third permutation of crossing cells. -/
theorem six_marks_force_three_permutations :
    ∀ rowMark colMark : Fin 3 → Fin 3,
      (∀ i, colMark (rowMark i) ≠ i) →
      (∀ i k l, k ≠ l → k ≠ rowMark i → l ≠ rowMark i →
        colMark k = i ∨ colMark l = i) →
      (∀ k i j, i ≠ j → i ≠ colMark k → j ≠ colMark k →
        rowMark i = k ∨ rowMark j = k) →
      Function.Bijective rowMark ∧ Function.Bijective colMark ∧
        ∃ crossing : Fin 3 → Fin 3, Function.Bijective crossing ∧
          ∀ i, crossing i ≠ rowMark i ∧ colMark (crossing i) ≠ i := by
  classical
  intro rowMark colMark hdisj hrow hcol
  have hsRow : Function.Surjective rowMark := by
    intro k
    obtain ⟨i, j, hij, hi, hj⟩ := two_others (colMark k)
    exact (hcol k i j hij hi hj).elim (fun h ↦ ⟨i, h⟩) (fun h ↦ ⟨j, h⟩)
  have hsCol : Function.Surjective colMark := by
    intro i
    obtain ⟨k, l, hkl, hk, hl⟩ := two_others (rowMark i)
    exact (hrow i k l hkl hk hl).elim (fun h ↦ ⟨k, h⟩) (fun h ↦ ⟨l, h⟩)
  have hiCol := Finite.injective_iff_surjective.mpr hsCol
  have existsCross (i : Fin 3) : ∃ k, k ≠ rowMark i ∧ colMark k ≠ i := by
    obtain ⟨m, hm⟩ := hsCol i
    obtain ⟨k, hk, hkm⟩ := third_value (rowMark i) m
    exact ⟨k, hk, fun e ↦ hkm (hiCol (e.trans hm.symm))⟩
  choose crossing hc using existsCross
  have hiCross : Function.Injective crossing := by
    intro i j hij
    obtain ⟨a, ha⟩ := hsRow (crossing i)
    have hab : a ≠ colMark (crossing i) := by
      rw [← ha]
      exact (hdisj a).symm
    have hi : i ≠ a := fun e ↦ (hc i).1 (ha.symm.trans (congrArg rowMark e).symm)
    have hj : j ≠ a := fun e ↦ (hc j).1 (hij.symm.trans (ha.symm.trans (congrArg rowMark e).symm))
    exact third_unique _ _ _ _ hab hi (hc i).2.symm hj
      (by simpa [hij] using (hc j).2.symm)
  exact ⟨⟨Finite.injective_iff_surjective.mpr hsRow, hsRow⟩, ⟨hiCol, hsCol⟩,
    ⟨crossing, ⟨hiCross, Finite.injective_iff_surjective.mp hiCross⟩, hc⟩⟩

/-- An elementary crossing block cannot be supplied by two leakage families
with, respectively, fixed right and left directions. Atoms outside the two
families can occur, but their pair restrictions to this block must vanish. -/
theorem crossing_impossible_of_two_leakage_rays {K : Type*} [Field K] {r : ℕ}
    (atoms : Fin r → Atom K) (hexact : Decomposition atoms) (out : Cell)
    (rightFamily leftFamily : Finset (Fin r)) (disjoint : Disjoint rightFamily leftFamily)
    (u v : Fin 3 → K) (alpha beta : Fin r → K)
    (hright : ∀ t ∈ rightFamily, ∀ j, (atoms t).middle j out.2 = alpha t * v j)
    (hleft : ∀ t ∈ leftFamily, ∀ j, (atoms t).left out.1 j = beta t * u j)
    (hvanish : ∀ t ∉ rightFamily ∪ leftFamily, ∀ j j',
      (atoms t).left out.1 j * (atoms t).middle j' out.2 = 0) : False := by
  classical
  let w (t : Fin r) := (atoms t).right out.2 out.1
  let x (j : Fin 3) := ∑ t ∈ rightFamily, (atoms t).left out.1 j * alpha t * w t
  let y (j' : Fin 3) := ∑ t ∈ leftFamily, beta t * (atoms t).middle j' out.2 * w t
  have hmatrix : Matrix.vecMulVec x v + Matrix.vecMulVec u y = (1 : M3 K) := by
    ext j j'
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, x, y, Finset.sum_mul, Finset.mul_sum]
    let f (t : Fin r) := (atoms t).left out.1 j * (atoms t).middle j' out.2 * w t
    have hrightSum :
        (∑ t ∈ rightFamily, (atoms t).left out.1 j * alpha t * w t * v j') =
          ∑ t ∈ rightFamily, f t := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      simp [f, hright t ht, mul_assoc, mul_left_comm, mul_comm]
    have hleftSum :
        (∑ t ∈ leftFamily, u j * (beta t * (atoms t).middle j' out.2 * w t)) =
          ∑ t ∈ leftFamily, f t := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      simp [f, hleft t ht, mul_assoc, mul_comm]
    rw [hrightSum, hleftSum, ← Finset.sum_union disjoint]
    have htotal : (∑ t ∈ rightFamily ∪ leftFamily, f t) = ∑ t, f t :=
      Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ by simp [f, hvanish t ht j j']
    rw [htotal]
    simpa [f, w, Rank22.entry, mmEntry, Matrix.one_apply] using
      hexact out.1 j j' out.2 out.2 out.1
  have h := BlockPair.equal_of_sub_rankOne_eq_scalar (c := (-1 : K)) (a := (1 : K)) x v u y
    (by simpa [sub_eq_add_neg] using hmatrix)
  rw [h] at hmatrix
  have hz := congrArg (fun p : M3 K ↦ p 0 0) hmatrix
  simp at hz

end Rank22.FourSlice

#print axioms Rank22.FourSlice.six_marks_force_three_permutations
#print axioms Rank22.FourSlice.crossing_impossible_of_two_leakage_rays
