import PairQuotient

/-!
# The Smirnov fixed-support pair obstruction

Surd AI. Lean formalization by GPT-6.2 Astra.

The binary support masks are from the first two slots of Smirnov's 20-term
border algorithm, `smirnov333-20-182-approx` in
https://github.com/arbenson/fast-matmul/tree/132358be7a6ab57c83dd5ce70ece460bd1ec5dfa/codegen/algorithms .
The triangular rows are those of `2_support` in `apa-pair-obstruction.json`.
For the last row the order of the two coordinates is reversed so its pivot
entry is the positive coordinate.
-/

namespace Rank22.SmirnovPair

open PairQuotient

/-- The row-major index of a matrix entry. -/
private def encode (ij : Leg) : ℕ := 3 * ij.1.val + ij.2.val

private def decode (n : ℕ) : Leg := (Fin.ofNat 3 (n / 3), Fin.ofNat 3 n)

private def leftCoordinate (p : Fin 81) : Leg := decode (p.val / 9)

private def middleCoordinate (p : Fin 81) : Leg := decode (p.val % 9)

private def leftMasks : Array ℕ :=
  #[325, 284, 152, 195, 268, 192, 195, 109, 24, 128,
    40, 170, 216, 199, 256, 138, 64, 56, 296, 8]

private def middleMasks : Array ℕ :=
  #[331, 288, 56, 73, 459, 12, 13, 68, 272, 28,
    164, 96, 8, 64, 384, 89, 270, 288, 128, 402]

def leftSupport (t : Fin 20) (ij : Leg) : Bool :=
  leftMasks[t.val]!.testBit (encode ij)

def middleSupport (t : Fin 20) (jk : Leg) : Bool :=
  middleMasks[t.val]!.testBit (encode jk)

private def pairSupport (p : Fin 81) (t : Fin 20) : Bool :=
  leftSupport t (leftCoordinate p) && middleSupport t (middleCoordinate p)

def pivotTerm (i : Fin 20) : Fin 20 :=
  (#[0, 6, 3, 15, 4, 7, 13, 11, 1, 10, 17, 2, 12, 8, 19, 18, 16, 5, 9, 14] :
    Array (Fin 20))[i.val]!

private def positiveCoordinate (i : Fin 20) : Fin 81 :=
  (#[8, 11, 3, 9, 18, 20, 6, 15, 23, 47, 50, 32, 30, 44, 31, 34, 62, 57, 65, 79] :
    Array (Fin 81))[i.val]!

private def sliceSupport (p : Fin 81) (ki : Leg) : Bool :=
  let ij := leftCoordinate p
  let jk := middleCoordinate p
  decide (ij.2 = jk.1 ∧ jk.2 = ki.1 ∧ ij.1 = ki.2)

-- The following statements replay the concrete certificate by kernel reduction.
set_option maxRecDepth 50000 in
private theorem sliceRowSupport :
    ∀ (i : Fin 20) (ki : Leg), sliceSupport (positiveCoordinate i) ki =
      (if i = 19 then sliceSupport 55 ki else false) := by decide

private theorem positiveDiagonal :
    ∀ i : Fin 20, pairSupport (positiveCoordinate i) (pivotTerm i) = true := by decide

private theorem negativeDiagonal : pairSupport 55 (pivotTerm 19) = false := by decide

set_option maxRecDepth 50000 in
private theorem positiveAbove :
    ∀ i j : Fin 20, i < j → pairSupport (positiveCoordinate i) (pivotTerm j) = false := by decide

private theorem last_not_lt : ∀ j : Fin 20, ¬ 19 < j := by decide

variable (K : Type*) [Field K]

/-- The first two factors can have arbitrary nonzero values in every prescribed
position. All other entries are zero. No condition on the third factors occurs. -/
def FixedSupport (first middle : Fin 20 → M3 K) : Prop :=
  (∀ t ij, first t ij.1 ij.2 ≠ 0 ↔ leftSupport t ij = true) ∧
  (∀ t jk, middle t jk.1 jk.2 ≠ 0 ↔ middleSupport t jk = true)

def prescribedPair (first middle : Fin 20 → M3 K) (t : Fin 20) : PairSpace K :=
  atomPair K ⟨first t, middle t, 0⟩

private def readAt (p : Fin 81) : PairSpace K →ₗ[K] K where
  toFun m := m (leftCoordinate p) (middleCoordinate p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def pivotRow (i : Fin 20) : PairSpace K →ₗ[K] K :=
  readAt K (positiveCoordinate i) - if i = 19 then readAt K 55 else 0

private theorem readAt_slice (p : Fin 81) (ki : Leg) :
    readAt K p (mmSlice K ki) = if sliceSupport p ki then 1 else 0 := by
  simp [readAt, mmSlice, mmEntry, sliceSupport]

private theorem pivotRow_kills_slices (i : Fin 20) :
    mmSliceSpace K ≤ LinearMap.ker (pivotRow K i) := by
  rw [mmSliceSpace, Submodule.span_le]
  rintro _ ⟨ki, rfl⟩
  change pivotRow K i (mmSlice K ki) = 0
  rw [pivotRow, LinearMap.sub_apply, readAt_slice]
  have hs := sliceRowSupport i ki
  by_cases hi : i = 19
  · simp only [if_pos hi] at hs ⊢
    rw [hs, readAt_slice, sub_self]
  · simp [hi] at hs
    simp [hi, hs]

private theorem pairEntry_ne_zero {first middle : Fin 20 → M3 K}
    (hs : FixedSupport K first middle) (p : Fin 81) (t : Fin 20) :
    readAt K p (prescribedPair K first middle t) ≠ 0 ↔ pairSupport p t = true := by
  change first t _ _ * middle t _ _ ≠ 0 ↔ _
  rw [mul_ne_zero_iff, hs.1, hs.2]
  simp [pairSupport]

private theorem pairEntry_zero {first middle : Fin 20 → M3 K}
    (hs : FixedSupport K first middle) {p : Fin 81} {t : Fin 20}
    (h : pairSupport p t = false) :
    readAt K p (prescribedPair K first middle t) = 0 := by
  by_contra hn
  have hp := (pairEntry_ne_zero K hs p t).mp hn
  simp [h] at hp

private theorem pivotRow_diagonal {first middle : Fin 20 → M3 K}
    (hs : FixedSupport K first middle) (i : Fin 20) :
    pivotRow K i (prescribedPair K first middle (pivotTerm i)) ≠ 0 := by
  have hpos := (pairEntry_ne_zero K hs _ _).mpr (positiveDiagonal i)
  rw [pivotRow, LinearMap.sub_apply]
  by_cases hi : i = 19
  · subst i
    rw [if_pos rfl, pairEntry_zero K hs negativeDiagonal, sub_zero]
    exact hpos
  · simpa [if_neg hi] using hpos

private theorem pivotRow_above {first middle : Fin 20 → M3 K}
    (hs : FixedSupport K first middle) (i j : Fin 20) (hij : i < j) :
    pivotRow K i (prescribedPair K first middle (pivotTerm j)) = 0 := by
  have hi : i ≠ 19 := fun he ↦ last_not_lt j (he ▸ hij)
  rw [pivotRow, LinearMap.sub_apply, if_neg hi, LinearMap.zero_apply, sub_zero]
  exact pairEntry_zero K hs (positiveAbove i j hij)

private theorem independent_of_triangular {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V]
    (columns : Fin n → V) (rows : Fin n → V →ₗ[K] K)
    (diagonal : ∀ i, rows i (columns i) ≠ 0)
    (above : ∀ i j, i < j → rows i (columns j) = 0) :
    LinearIndependent K columns := by
  rw [Fintype.linearIndependent_iff]
  intro coefficients hsum i
  refine Fin.strong_induction_on (motive := fun t ↦ coefficients t = 0) ?_ i
  intro t ih
  have hz : ∑ j, coefficients j * rows t (columns j) = 0 := by
    simpa only [map_sum, map_smul, map_zero, smul_eq_mul] using congrArg (rows t) hsum
  rw [Finset.sum_eq_single t (fun j _ hj ↦ ?_) (by simp)] at hz
  · exact (mul_eq_zero.mp hz).resolve_right (diagonal t)
  · rcases lt_or_gt_of_ne hj with h | h
    · rw [ih j h, zero_mul]
    · rw [above t j h, mul_zero]

/-- The twenty Smirnov pairs have independent images in the quotient by the
actual 3×3 trace tensor's third-slot slices. -/
theorem quotient_independent {first middle : Fin 20 → M3 K}
    (hs : FixedSupport K first middle) :
    LinearIndependent K (fun i ↦
      (mmSliceSpace K).mkQ (prescribedPair K first middle (pivotTerm i))) := by
  apply independent_of_triangular K _
    (fun i ↦ (mmSliceSpace K).liftQ (pivotRow K i) (pivotRow_kills_slices K i))
  · exact pivotRow_diagonal K hs
  · exact pivotRow_above K hs

/-- Any exact decomposition whose first-two-factor span contains the twenty
fixed-support Smirnov pairs modulo the slice space needs at least 29 products. -/
theorem length_ge_29_of_span {r : ℕ} (atoms : Fin r → Atom K) (exactTensor : Decomposition atoms)
    (first middle : Fin 20 → M3 K) (hs : FixedSupport K first middle)
    (contained : ∀ t, (mmSliceSpace K).mkQ (prescribedPair K first middle t) ∈
      (Submodule.span K (Set.range fun s ↦ atomPair K (atoms s))).map (mmSliceSpace K).mkQ) :
    29 ≤ r := by
  exact length_ge_nine_add K atoms exactTensor _ (fun i ↦ contained (pivotTerm i))
    (quotient_independent K hs)

/-- In particular, keeping twenty pairs with the Smirnov supports among the
atoms enforces the bound. The coefficients and every third factor are free. -/
theorem length_ge_29_preserving_pairs {r : ℕ} (atoms : Fin r → Atom K)
    (exactTensor : Decomposition atoms) (chosen : Fin 20 → Fin r)
    (hs : FixedSupport K (fun t ↦ (atoms (chosen t)).left) (fun t ↦ (atoms (chosen t)).middle)) :
    29 ≤ r := by
  apply length_ge_29_of_span K atoms exactTensor _ _ hs
  intro t
  exact Submodule.mem_map.mpr ⟨atomPair K (atoms (chosen t)),
    Submodule.subset_span ⟨chosen t, rfl⟩, rfl⟩

end Rank22.SmirnovPair

#print axioms Rank22.SmirnovPair.quotient_independent
#print axioms Rank22.SmirnovPair.length_ge_29_of_span
#print axioms Rank22.SmirnovPair.length_ge_29_preserving_pairs
