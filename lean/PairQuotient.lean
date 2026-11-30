import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import TwoPole

/-!
# A quotient bound for pair spans

Surd AI. Lean formalization by GPT-6.2 Astra.
-/

namespace Rank22.PairQuotient

section Dimension

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- A span of `r` pairs containing `D` and supporting `k` independent classes in
the quotient by `D` needs at least `finrank K D + k` generators. -/
theorem finrank_add_le {r k : ℕ} (D : Submodule K E) (pairs : Fin r → E)
    (hD : D ≤ Submodule.span K (Set.range pairs))
    (classes : Fin k → E ⧸ D)
    (hclasses : ∀ i, classes i ∈ (Submodule.span K (Set.range pairs)).map D.mkQ)
    (hindependent : LinearIndependent K classes) :
    Module.finrank K D + k ≤ r := by
  classical
  let P := Submodule.span K (Set.range pairs)
  letI : Module.Finite K P := Module.Finite.span_of_finite K (Set.finite_range pairs)
  let q := D.mkQ.comp P.subtype
  have hker : LinearMap.ker q = D.comap P.subtype := by
    change LinearMap.ker (D.mkQ.comp P.subtype) = _
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have himage : LinearMap.range q = P.map D.mkQ := by
    change LinearMap.range (D.mkQ.comp P.subtype) = _
    rw [LinearMap.range_comp, Submodule.range_subtype]
  letI : Module.Finite K (LinearMap.range q) := Module.Finite.range q
  have hclasses_le : Submodule.span K (Set.range classes) ≤ LinearMap.range q := by
    rw [himage, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hclasses i
  have hclassrank : k ≤ Module.finrank K (LinearMap.range q) := by
    simpa [finrank_span_eq_card hindependent] using (Submodule.finrank_mono hclasses_le)
  have hdim := q.finrank_range_add_finrank_ker
  rw [hker, (Submodule.comapSubtypeEquivOfLe hD).finrank_eq] at hdim
  have hP : Module.finrank K P ≤ r := by
    simpa [P] using (finrank_range_le_card (R := K) pairs)
  calc
    Module.finrank K D + k ≤ Module.finrank K D + Module.finrank K (LinearMap.range q) :=
      Nat.add_le_add_left hclassrank _
    _ = Module.finrank K P := by rw [Nat.add_comm, hdim]
    _ ≤ r := hP

end Dimension

section MatrixMultiplication

variable (K : Type*) [Field K]

abbrev Leg := Fin 3 × Fin 3

/-- The first two matrix slots in their ordered coordinate basis. -/
abbrev PairSpace := Matrix Leg Leg K

/-- The pair belonging to one atom, retaining its first two factors. -/
def atomPair (a : Atom K) : PairSpace K :=
  fun ij jk ↦ a.left ij.1 ij.2 * a.middle jk.1 jk.2

/-- Slice the trace tensor in the third slot at the coordinate `(k,i)`. -/
def mmSlice (ki : Leg) : PairSpace K :=
  fun ij jk ↦ mmEntry K ij.1 ij.2 jk.1 jk.2 ki.1 ki.2

def mmSliceSpace : Submodule K (PairSpace K) :=
  Submodule.span K (Set.range (mmSlice K))

/-- Read off the nine distinct positions of the slices where the middle index is zero. -/
def readSlice : PairSpace K →ₗ[K] (Leg → K) where
  toFun p ki := p (ki.2, 0) (0, ki.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem readSlice_mmSlice (ki : Leg) : readSlice K (mmSlice K ki) = Pi.single ki 1 := by
  funext lj
  by_cases h : lj = ki
  · subst lj
    simp [readSlice, mmSlice, mmEntry]
  · rw [Pi.single_eq_of_ne h]
    have h' : ¬ (lj.1 = ki.1 ∧ lj.2 = ki.2) := fun e ↦ h (Prod.ext e.1 e.2)
    simp [readSlice, mmSlice, mmEntry, h']

theorem mmSlice_independent : LinearIndependent K (mmSlice K) := by
  apply LinearIndependent.of_comp (readSlice K)
  have h : (readSlice K) ∘ (mmSlice K) = ⇑(Pi.basisFun K Leg) := by
    funext i
    simp [readSlice_mmSlice]
  rw [h]
  exact (Pi.basisFun K Leg).linearIndependent

theorem finrank_mmSliceSpace : Module.finrank K (mmSliceSpace K) = 9 := by
  simpa [mmSliceSpace, Fintype.card_prod] using
    (finrank_span_eq_card (mmSlice_independent K))

/-- Every true decomposition of the matrix multiplication tensor spans all its
third-slot slices with its first-two-slot pairs. -/
theorem mmSliceSpace_le_atomPair_span {r : ℕ} (atoms : Fin r → Atom K)
    (h : Decomposition atoms) :
    mmSliceSpace K ≤ Submodule.span K (Set.range fun s ↦ atomPair K (atoms s)) := by
  classical
  rw [mmSliceSpace, Submodule.span_le]
  rintro _ ⟨ki, rfl⟩
  have hs : (∑ s, (atoms s).right ki.1 ki.2 • atomPair K (atoms s)) = mmSlice K ki := by
    funext ij jk
    rw [Matrix.sum_apply]
    calc
      _ = ∑ s, entry (atoms s) ij.1 ij.2 jk.1 jk.2 ki.1 ki.2 := by
        apply Finset.sum_congr rfl
        intro s _
        simp only [Matrix.smul_apply, smul_eq_mul, atomPair, entry, mul_comm ((atoms s).right ki.1 ki.2)]
      _ = _ := h ij.1 ij.2 jk.1 jk.2 ki.1 ki.2
  rw [← hs]
  exact Submodule.sum_mem _ fun s _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

/-- A true decomposition admitting `k` specified independent classes of its
pair span in the quotient by the trace tensor slices has at least `9+k` atoms. -/
theorem length_ge_nine_add {r k : ℕ} (atoms : Fin r → Atom K) (h : Decomposition atoms)
    (classes : Fin k → PairSpace K ⧸ mmSliceSpace K)
    (hclasses : ∀ i, classes i ∈
      (Submodule.span K (Set.range fun s ↦ atomPair K (atoms s))).map (mmSliceSpace K).mkQ)
    (hindependent : LinearIndependent K classes) : 9 + k ≤ r := by
  simpa only [finrank_mmSliceSpace] using
    finrank_add_le (mmSliceSpace K) (fun s ↦ atomPair K (atoms s))
      (mmSliceSpace_le_atomPair_span K atoms h) classes hclasses hindependent

end MatrixMultiplication

end Rank22.PairQuotient

#print axioms Rank22.PairQuotient.finrank_add_le
#print axioms Rank22.PairQuotient.mmSlice_independent
#print axioms Rank22.PairQuotient.finrank_mmSliceSpace
#print axioms Rank22.PairQuotient.mmSliceSpace_le_atomPair_span
#print axioms Rank22.PairQuotient.length_ge_nine_add
