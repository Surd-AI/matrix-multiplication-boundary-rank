import RectangularCut
import Mathlib.Tactic.Abel

/-!
# Incidence bounds for pair spaces under rectangular projections

Surd AI. Lean formalization by GPT-6.2 Astra.
-/

namespace Rank22.PairSlabIncidence

section Dimension

variable {K E V : Type*} [Field K] [AddCommGroup E] [Module K E] [Module.Finite K E]
variable [AddCommGroup V] [Module K V]

/-- If the selected generator span and the target slab lie in the projection
kernel, their intersection must absorb any excess over the dimension budget. -/
theorem overlap_budget {r ell : ℕ} (P G D : Submodule K E) (projection : E →ₗ[K] V)
    (spanRank : Module.finrank K P ≤ r) (rangeRank : ell ≤ Module.finrank K (P.map projection))
    (hG : G ≤ P) (hD : D ≤ P)
    (kG : G ≤ LinearMap.ker projection) (kD : D ≤ LinearMap.ker projection) :
    ell + Module.finrank K G + Module.finrank K D ≤
      r + Module.finrank K (G ⊓ D : Submodule K E) := by
  let restricted := projection.comp P.subtype
  let reserved := (G ⊔ D : Submodule K E).comap P.subtype
  have hle : reserved ≤ LinearMap.ker restricted := fun _ hx ↦ (sup_le kG kD) hx
  have hd : Module.finrank K reserved = Module.finrank K (G ⊔ D : Submodule K E) :=
    (Submodule.comapSubtypeEquivOfLe (sup_le hG hD)).finrank_eq
  have hrange : LinearMap.range restricted = P.map projection := by
    change LinearMap.range (projection.comp P.subtype) = _
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hsum := restricted.finrank_range_add_finrank_ker
  rw [hrange] at hsum
  have hker := Submodule.finrank_mono hle
  rw [hd] at hker
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq G D
  omega

/-- Apply the budget to an independent subfamily of the original input pairs. -/
theorem independent_pair_overlap_budget {r ell k : ℕ} (pairs : Fin r → E)
    (project : E →ₗ[K] V) (selected : Fin k ↪ Fin r) (D : Submodule K E)
    (independent : LinearIndependent K pairs)
    (included : D ≤ Submodule.span K (Set.range pairs))
    (outside : D ≤ LinearMap.ker project)
    (selectedOutside : ∀ i, project (pairs (selected i)) = 0)
    (rangeRank : ell ≤ Module.finrank K ((Submodule.span K (Set.range pairs)).map project)) :
    ell + k + Module.finrank K D ≤
      r + Module.finrank K (Submodule.span K (Set.range (pairs ∘ selected)) ⊓ D : Submodule K E) := by
  let P := Submodule.span K (Set.range pairs)
  let G := Submodule.span K (Set.range (pairs ∘ selected))
  have hdimP : Module.finrank K P ≤ r := by
    simpa [P] using (finrank_range_le_card (R := K) pairs)
  have hG : G ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨selected i,rfl⟩
  have kG : G ≤ LinearMap.ker project := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact selectedOutside i
  have h := overlap_budget P G D project hdimP rangeRank hG included kG outside
  have hdimG : Module.finrank K G = k := by
    simpa [G] using finrank_span_eq_card (independent.comp selected selected.injective)
  rw [hdimG] at h
  exact h

end Dimension

/-- Number of terms confined to one physical input row direction, given the
rectangular rank 15 and the one-row rank of the output intersection. -/
theorem line_card_le_four {r k d : ℕ} (short : r ≤ 21)
    (budget : 15 + k + 3 ≤ r + d) (localRank : 3 * d ≤ k) :
    k ≤ 4 := by omega

/-- Number of terms confined to a physical input row plane. The three lower
bounds refer to four-, five-, and six-dimensional output intersections. -/
theorem plane_card_le_nine {r k d : ℕ} (short : r ≤ 21) (dim : d ≤ 6)
    (budget : 9 + k + 6 ≤ r + d) (rankFour : 4 ≤ d → 11 ≤ k)
    (rankFive : 5 ≤ d → 12 ≤ k) (rankSix : 6 ≤ d → 15 ≤ k) :
    k ≤ 9 := by omega

section Pointwise

variable {K E W : Type*} [Field K] [AddCommGroup E] [Module K E]
variable [AddCommGroup W] [Module K W]

private theorem disjoint_mem_eq_zero {p q : Submodule K W} (h : Disjoint p q)
    {w : W} (hp : w ∈ p) (hq : w ∈ q) : w = 0 := by
  have hw : w ∈ p ⊓ q := ⟨hp,hq⟩
  rw [h.eq_bot] at hw
  simpa using hw

private theorem scalar_eq_at_two (f g : E →ₗ[K] W) (x y : E)
    (hx : f x ≠ 0) (hy : f y ≠ 0)
    (disj : Disjoint (Submodule.span K {f x}) (Submodule.span K {f y}))
    (point : ∀ z, f z ≠ 0 → ∃ c : K, g z = c • f z)
    (a b : K) (ha : g x = a • f x) (hb : g y = b • f y) : a = b := by
  have hxy : f (x+y) ≠ 0 := by
    intro ht
    rw [map_add] at ht
    have hs : f x = -f y := eq_neg_iff_add_eq_zero.mpr ht
    have hm : f x ∈ Submodule.span K {f y} := by
      rw [hs]
      exact (Submodule.span K {f y}).neg_mem (Submodule.mem_span_singleton_self _)
    exact hx (disjoint_mem_eq_zero disj (Submodule.mem_span_singleton_self _) hm)
  obtain ⟨c,hc⟩ := point (x+y) hxy
  rw [map_add, map_add, ha, hb, smul_add] at hc
  have he : (a-c) • f x = (c-b) • f y := by
    rw [sub_smul, sub_smul]
    calc
      a • f x - c • f x = (a • f x + b • f y) - c • f x - b • f y := by abel
      _ = _ := by rw [hc]; abel
  have hzL : (a-c) • f x = 0 := disjoint_mem_eq_zero disj
    ((Submodule.span K {f x}).smul_mem (a-c) (Submodule.mem_span_singleton_self _))
    (he.symm ▸ (Submodule.span K {f y}).smul_mem (c-b) (Submodule.mem_span_singleton_self _))
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hzL).resolve_right hx)).trans
    (sub_eq_zero.mp ((smul_eq_zero.mp (he.symm.trans hzL)).resolve_right hy))

/-- Pointwise-proportional maps are scalar multiples as soon as the first
map has two independent image directions. -/
theorem proportional_of_two_image_rays (f g : E →ₗ[K] W) (u v : E)
    (hu : f u ≠ 0) (hv : f v ≠ 0)
    (disj : Disjoint (Submodule.span K {f u}) (Submodule.span K {f v}))
    (point : ∀ z, f z ≠ 0 → ∃ c : K, g z = c • f z) :
    ∃ c : K, g = c • f := by
  obtain ⟨a,ha⟩ := point u hu
  obtain ⟨b,hb⟩ := point v hv
  have hab := scalar_eq_at_two f g u v hu hv disj point a b ha hb
  rw [← hab] at hb
  refine ⟨a, LinearMap.ext fun x ↦ ?_⟩
  change g x = a • f x
  by_cases hx : f x = 0
  · have combine (y : E) (hy : f y ≠ 0) (hy' : g y = a • f y) :
        g x ∈ Submodule.span K {f y} := by
      obtain ⟨c,hc⟩ := point (x+y) (by simpa [map_add,hx] using hy)
      rw [map_add,map_add,hx,zero_add,hy'] at hc
      apply Submodule.mem_span_singleton.mpr
      refine ⟨c-a,?_⟩
      rw [sub_smul,← hc,add_sub_cancel_right]
    rw [hx,smul_zero]
    exact disjoint_mem_eq_zero disj (combine u hu ha) (combine v hv hb)
  · obtain ⟨c,hc⟩ := point x hx
    by_cases hxu : f x ∈ Submodule.span K {f u}
    · have hle : Submodule.span K {f x} ≤ Submodule.span K {f u} :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxu)
      have hca := scalar_eq_at_two f g x v hx hv (disj.mono_left hle) point c a hc hb
      simpa only [hca] using hc
    · have hca := scalar_eq_at_two f g x u hx hu
        (Submodule.disjoint_span_singleton_of_notMem hxu).symm point c a hc ha
      simpa only [hca] using hc

/-- Independent pointwise-collinear maps have a common one-dimensional image.
The hypotheses say neither map is a scalar multiple of the other. -/
theorem common_image_line (f g : E →ₗ[K] W)
    (point : ∀ z, f z ≠ 0 → ∃ c : K, g z = c • f z)
    (pointRev : ∀ z, g z ≠ 0 → ∃ c : K, f z = c • g z)
    (notForward : ¬ ∃ c : K, g = c • f)
    (notReverse : ¬ ∃ c : K, f = c • g) :
    ∃ w : W, w ≠ 0 ∧ LinearMap.range f ≤ Submodule.span K {w} ∧
      LinearMap.range g ≤ Submodule.span K {w} := by
  classical
  have exf : ∃ u, f u ≠ 0 := by
    by_contra no
    push Not at no
    exact notReverse ⟨0, LinearMap.ext (by simpa using no)⟩
  have exg : ∃ u, g u ≠ 0 := by
    by_contra no
    push Not at no
    exact notForward ⟨0, LinearMap.ext (by simpa using no)⟩
  obtain ⟨x,hx,hxg⟩ : ∃ x, f x ≠ 0 ∧ g x ≠ 0 := by
    obtain ⟨u,hu⟩ := exf
    obtain ⟨v,hv⟩ := exg
    by_cases hgu : g u = 0
    · by_cases hfv : f v = 0
      · exact ⟨u+v, by simpa [map_add,hfv] using hu, by simpa [map_add,hgu] using hv⟩
      · exact ⟨v,hfv,hv⟩
    · exact ⟨u,hu,hgu⟩
  have range_line (a b : E →ₗ[K] W) (ha : a x ≠ 0)
      (pt : ∀ z, a z ≠ 0 → ∃ c : K, b z = c • a z)
      (hn : ¬ ∃ c : K, b = c • a) : LinearMap.range a ≤ Submodule.span K {a x} := by
    rintro _ ⟨y,rfl⟩
    by_contra hy
    have hny : a y ≠ 0 := fun h ↦ hy (h.symm ▸ Submodule.zero_mem _)
    exact hn (proportional_of_two_image_rays a b x y ha hny
      (Submodule.disjoint_span_singleton_of_notMem hy) pt)
  obtain ⟨c,hc⟩ := point x hx
  have hin : g x ∈ Submodule.span K {f x} := Submodule.mem_span_singleton.mpr ⟨c,hc.symm⟩
  exact ⟨f x, hx, range_line f g hx point notForward,
    (range_line g f hxg pointRev notReverse).trans (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hin))⟩

end Pointwise

end Rank22.PairSlabIncidence

#print axioms Rank22.PairSlabIncidence.overlap_budget
#print axioms Rank22.PairSlabIncidence.independent_pair_overlap_budget
#print axioms Rank22.PairSlabIncidence.line_card_le_four
#print axioms Rank22.PairSlabIncidence.plane_card_le_nine
#print axioms Rank22.PairSlabIncidence.proportional_of_two_image_rays
#print axioms Rank22.PairSlabIncidence.common_image_line
