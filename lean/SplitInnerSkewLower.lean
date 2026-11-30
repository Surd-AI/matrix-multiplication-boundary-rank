import SplitInnerSkew

/-!
# Fourteen products are necessary for the three antisymmetric outputs

Surd AI. GPT-6.2 Astra formalized the Koszul flattening lower bound.
-/

namespace Rank22.SplitInnerSkew

abbrev FlatIndex := Fin 3 × Fin 9

private def altZ (k h l : Fin 3) : ℤ :=
  ReflectionSkew.target (innerChannel 0 h) (innerChannel 0 l) k

private def targetFlatZ : Matrix FlatIndex FlatIndex ℤ :=
  fun x y ↦ ∑ k : Fin 3, altZ k x.1 y.1 * ReflectionSkew.target x.2 y.2 k

private def twiceInvZ : Matrix FlatIndex FlatIndex ℤ := fun x y ↦
  if x.2.val / 3 ≠ y.2.val / 3 then 0 else
    (if x.1.val = x.2.val % 3 ∧ y.1.val = y.2.val % 3 then 1 else 0) -
      (if x.1.val = y.2.val % 3 ∧ y.1.val = x.2.val % 3 then 2 else 0)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6500000 in
private theorem inverse_check : ∀ x y : FlatIndex,
    (twiceInvZ * targetFlatZ) x y = if x = y then 2 else 0 := by decide

variable (K : Type*) [Field K]

private def targetFlat : Matrix FlatIndex FlatIndex K := targetFlatZ.map (Int.castRingHom K)

private theorem target_rank_ge27 (nonzeroTwo : (2 : K) ≠ 0) :
    27 ≤ (targetFlat K).rank := by
  classical
  let I : Matrix FlatIndex FlatIndex K := twiceInvZ.map (Int.castRingHom K)
  let two : FlatIndex → K := fun _ ↦ 2
  have hprod : I * targetFlat K = Matrix.diagonal two := by
    funext x y
    have h := congrArg (fun z : ℤ ↦ (z : K)) (inverse_check x y)
    by_cases he : x = y
    · subst y
      simpa [I, targetFlat, Matrix.mul_apply, two] using h
    · simpa [I, targetFlat, Matrix.mul_apply, Matrix.diagonal_apply, he, two] using h
  have hl := Matrix.rank_mul_le_right I (targetFlat K)
  rw [hprod, Matrix.rank_diagonal] at hl
  simpa [two, nonzeroTwo, Fintype.card_prod] using hl

private def skewMatrix (w : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  ![![0,w 0,w 1],![-w 0,0,w 2],![-w 1,-w 2,0]]

private def altTable : Fin 3 → Fin 3 → Fin 3 → ℤ :=
  ![![![0,1,0],![-1,0,0],![0,0,0]],
    ![![0,0,1],![0,0,0],![-1,0,0]],
    ![![0,0,0],![0,0,1],![0,-1,0]]]

private theorem alt_table_check : ∀ k h l, altZ k h l = altTable k h l := by decide

private theorem skew_matrix_entry (w : Fin 3 → K) (h l : Fin 3) :
    skewMatrix K w h l = ∑ k : Fin 3, (altZ k h l : K) * w k := by
  fin_cases h <;> fin_cases l <;>
    norm_num [skewMatrix, alt_table_check, altTable, Fin.sum_univ_three, Matrix.cons_val_two]

private theorem skew_rank_le_two (w : Fin 3 → K) : (skewMatrix K w).rank ≤ 2 := by
  classical
  by_cases hz : w = 0
  · subst w
    have hm : skewMatrix K 0 = 0 := by
      ext h l
      fin_cases h <;> fin_cases l <;> simp [skewMatrix]
    rw [hm, Matrix.rank_zero]
    decide
  let v : Fin 3 → K := ![w 2,-w 1,w 0]
  have hv : v ≠ 0 := by
    intro he
    apply hz
    funext i
    fin_cases i
    · simpa [v] using congrFun he (2 : Fin 3)
    · simpa [v] using congrFun he (1 : Fin 3)
    · simpa [v] using congrFun he (0 : Fin 3)
  have hzero : (skewMatrix K w).mulVecLin v = 0 := by
    funext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, skewMatrix, v] <;> ring
  have hle : Submodule.span K {v} ≤ LinearMap.ker (skewMatrix K w).mulVecLin :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzero)
  have hk := Submodule.finrank_mono hle
  rw [finrank_span_singleton hv] at hk
  have hd := (skewMatrix K w).mulVecLin.finrank_range_add_finrank_ker
  change (skewMatrix K w).rank + _ = _ at hd
  simp at hd
  omega

/-- The Koszul flattening on the three-dimensional output slot. -/
def koszulFlattening (R : Type*) [Ring R] {I : Type*} (T : I → I → Fin 3 → R) :
    Matrix (Fin 3 × I) (Fin 3 × I) R :=
  fun x y ↦ ∑ k : Fin 3, (altZ k x.1 y.1 : R) * T x.2 y.2 k

private def flatProduct {I : Type*} (u v : I → K) (w : Fin 3 → K) :
    Matrix (Fin 3 × I) (Fin 3 × I) K :=
  koszulFlattening K fun i j k ↦ u i * v j * w k

private theorem product_rank_le_two {I : Type*} [Fintype I] (u v : I → K) (w : Fin 3 → K) :
    (flatProduct K u v w).rank ≤ 2 := by
  let A : Matrix (Fin 3 × I) (Fin 3) K := fun x k ↦ if x.1 = k then u x.2 else 0
  let B : Matrix (Fin 3) (Fin 3 × I) K := fun k y ↦ if k = y.1 then v y.2 else 0
  have fac : flatProduct K u v w = (A * skewMatrix K w) * B := by
    have hA (x : Fin 3 × I) (k : Fin 3) : (A * skewMatrix K w) x k =
        u x.2 * skewMatrix K w x.1 k := by
      classical
      rw [Matrix.mul_apply, Finset.sum_eq_single x.1]
      · simp [A]
      · intro s _ ne
        simp [A, ne.symm]
      · simp
    funext x y
    rw [Matrix.mul_apply, Finset.sum_eq_single y.1]
    · rw [hA, skew_matrix_entry]
      simp only [B, if_pos rfl, flatProduct, koszulFlattening, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    · intro k _ ne
      simp [B, ne]
    · simp
  rw [fac]
  exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans
    (skew_rank_le_two K w)

private theorem flat_rank_add_le {I : Type*} [Fintype I]
    (A B : Matrix (Fin 3 × I) (Fin 3 × I) K) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private theorem flat_sum_rank_le {I : Type*} [Fintype I] {r : ℕ}
    (M : Fin r → Matrix (Fin 3 × I) (Fin 3 × I) K)
    (hM : ∀ i, (M i).rank ≤ 2) : (∑ i, M i).rank ≤ 2 * r := by
  classical
  have bound (s : Finset (Fin r)) : (∑ i ∈ s, M i).rank ≤ 2 * s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s notMem ih =>
      rw [Finset.sum_insert notMem, Finset.card_insert_of_notMem notMem]
      have h := flat_rank_add_le K (M i) (∑ j ∈ s, M j)
      have hi := hM i
      omega
  simpa using bound Finset.univ

/-- Each ordered product accounts for at most two units of Koszul rank. -/
theorem koszul_rank_le_twice_length {I : Type*} [Fintype I] {r : ℕ}
    (T : I → I → Fin 3 → K) (u v : Fin r → I → K) (w : Fin r → Fin 3 → K)
    (exactTensor : ∀ i j k, (∑ s, u s i * v s j * w s k) = T i j k) :
    (koszulFlattening K T).rank ≤ 2 * r := by
  have hsum : (∑ s, flatProduct K (u s) (v s) (w s)) = koszulFlattening K T := by
    funext x y
    simp only [Matrix.sum_apply, flatProduct, koszulFlattening]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.mul_sum, exactTensor]
  rw [← hsum]
  exact flat_sum_rank_le K _ (fun s ↦ product_rank_le_two K (u s) (v s) (w s))

/-- Unrestricted bilinear decompositions of the three antisymmetric outputs
need at least fourteen ordered products, over every field of characteristic
different from two. -/
theorem antisymmetric_length_ge_fourteen (nonzeroTwo : (2 : K) ≠ 0) {r : ℕ}
    (u v : Fin r → Fin 9 → K) (w : Fin r → Fin 3 → K)
    (exactTensor : ∀ (i j : Fin 9) (k : Fin 3),
      (∑ s, u s i * v s j * w s k) = (ReflectionSkew.target i j k : K)) : 14 ≤ r := by
  have hsum : (∑ s, flatProduct K (u s) (v s) (w s)) = targetFlat K := by
    funext x y
    simp only [Matrix.sum_apply, flatProduct, koszulFlattening]
    rw [Finset.sum_comm]
    change (∑ k : Fin 3, ∑ s : Fin r, (altZ k x.1 y.1 : K) * (u s x.2 * v s y.2 * w s k)) = _
    simp only [targetFlat, targetFlatZ, Matrix.map_apply, Int.coe_castRingHom, Int.cast_sum, Int.cast_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.mul_sum, exactTensor]
  have hu := flat_sum_rank_le K (fun s ↦ flatProduct K (u s) (v s) (w s))
    (fun s ↦ product_rank_le_two K (u s) (v s) (w s))
  rw [hsum] at hu
  have hl := target_rank_ge27 K nonzeroTwo
  omega

end Rank22.SplitInnerSkew

#print axioms Rank22.SplitInnerSkew.antisymmetric_length_ge_fourteen
