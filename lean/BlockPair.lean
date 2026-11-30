import PairQuotient

/-!
# A projective-direction bound for paired matrix blocks

Surd AI. Lean formalization by GPT-6.2 Astra.
-/

namespace Rank22.BlockPair

variable {K E V : Type*} [Field K]
variable [AddCommGroup E] [Module K E] [AddCommGroup V] [Module K V]

/-- If a projection sees only three generator directions and proportional
images lift to proportional generators, the full span has dimension at most three. -/
theorem finrank_le_three_of_projected_directions {r : ℕ} (pairs : Fin r → E)
    (projection : E →ₗ[K] V) (representatives : Fin 3 → Fin r)
    (directions : ∀ i, ∃ (j : Fin 3) (c : K),
      projection (pairs i) = c • projection (pairs (representatives j)))
    (separation : ∀ i j (c : K), projection (pairs i) = c • projection (pairs j) →
      pairs i = c • pairs j) :
    Module.finrank K (Submodule.span K (Set.range pairs)) ≤ 3 := by
  let small := Submodule.span K (Set.range (pairs ∘ representatives))
  letI : Module.Finite K small := Module.Finite.span_of_finite K (Set.finite_range _)
  have hle : Submodule.span K (Set.range pairs) ≤ small := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, c, hj⟩ := directions i
    rw [separation i (representatives j) c hj]
    exact small.smul_mem c (Submodule.subset_span ⟨j, rfl⟩)
  exact (Submodule.finrank_mono hle).trans (by simpa [small] using
    (finrank_range_le_card (R := K) (pairs ∘ representatives)))

/-- A positive-dimensional subspace `D` of the kernel reserves its dimension.
If a three-dimensional projected span would force only three directions,
the full span must have dimension at least `finrank K D + 4`. The separation
hypothesis excludes two distinct generators differing by an element of `D`
after a scaling. -/
theorem finrank_add_four_of_projection {r : ℕ} (pairs : Fin r → E)
    (projection : E →ₗ[K] V) (D : Submodule K E)
    (positive : 0 < Module.finrank K D)
    (included : D ≤ Submodule.span K (Set.range pairs))
    (inKernel : D ≤ LinearMap.ker projection)
    (localRank : 3 ≤ Module.finrank K ((Submodule.span K (Set.range pairs)).map projection))
    (localAxes : Module.finrank K ((Submodule.span K (Set.range pairs)).map projection) = 3 →
      ∃ representatives : Fin 3 → Fin r,
        ∀ i, ∃ (j : Fin 3) (c : K), projection (pairs i) = c • projection (pairs (representatives j)))
    (separation : ∀ i j (c : K), pairs i - c • pairs j ∈ D → pairs i = c • pairs j) :
    Module.finrank K D + 4 ≤ Module.finrank K (Submodule.span K (Set.range pairs)) := by
  classical
  let P := Submodule.span K (Set.range pairs)
  letI : Module.Finite K P := Module.Finite.span_of_finite K (Set.finite_range pairs)
  let q := projection.comp P.subtype
  let kernelPart := D.comap P.subtype
  have part_le : kernelPart ≤ LinearMap.ker q := by
    intro x hx
    exact inKernel hx
  have part_dim : Module.finrank K kernelPart = Module.finrank K D :=
    (Submodule.comapSubtypeEquivOfLe included).finrank_eq
  have image_eq : LinearMap.range q = P.map projection := by
    change LinearMap.range (projection.comp P.subtype) = _
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have dim_sum := q.finrank_range_add_finrank_ker
  rw [image_eq] at dim_sum
  have room := Submodule.finrank_mono part_le
  rw [part_dim] at room
  change _ ≤ Module.finrank K P
  by_contra tooSmall
  change 3 ≤ Module.finrank K (P.map projection) at localRank
  have three : Module.finrank K (P.map projection) = 3 := by omega
  have equalDims : Module.finrank K kernelPart = Module.finrank K (LinearMap.ker q) := by omega
  have kernel_eq := Submodule.eq_of_le_of_finrank_eq part_le equalDims
  obtain ⟨representatives, directions⟩ := localAxes three
  have few : Module.finrank K P ≤ 3 := by
    apply finrank_le_three_of_projected_directions pairs projection representatives directions
    intro i j c hij
    have hmem (s : Fin r) : pairs s ∈ P := Submodule.subset_span ⟨s, rfl⟩
    let x : P := ⟨pairs i - c • pairs j, P.sub_mem (hmem i) (P.smul_mem c (hmem j))⟩
    have hx : x ∈ LinearMap.ker q := by
      change projection (pairs i - c • pairs j) = 0
      simp [hij]
    rw [← kernel_eq] at hx
    exact separation i j c hx
  omega

end Rank22.BlockPair

#print axioms Rank22.BlockPair.finrank_le_three_of_projected_directions
#print axioms Rank22.BlockPair.finrank_add_four_of_projection
