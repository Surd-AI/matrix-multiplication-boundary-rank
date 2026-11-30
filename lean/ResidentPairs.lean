import RectangularCutAtoms

/-! Surd AI. A dimension bound for locally supported pairs in exact decompositions. -/

namespace Rank22.ResidentPairs

open PairQuotient RectangularCut

variable {K : Type*} [Field K]

private theorem slice_sum {r : ℕ} (atoms : Fin r → Atom K) (h : Decomposition atoms) (out : Cell) :
    (∑ s, (atoms s).right out.2 out.1 • atomPair K (atoms s)) =
      mmSlice K (out.2, out.1) := by
  funext ij jk
  rw [Matrix.sum_apply]
  calc
    _ = ∑ s, entry (atoms s) ij.1 ij.2 jk.1 jk.2 out.2 out.1 := by
      apply Finset.sum_congr rfl
      intro s _
      simp only [Matrix.smul_apply, smul_eq_mul, atomPair, entry, mul_comm ((atoms s).right out.2 out.1)]
    _ = _ := h ij.1 ij.2 jk.1 jk.2 out.2 out.1

/-- Even without independence, at least two active pairs must leak outside the
cell if one does. A single nonzero leak cannot cancel in an elementary slice. -/
theorem exists_second_leak {r : ℕ} (atoms : Fin r → Atom K) (h : Decomposition atoms)
    (out : Cell) (t : Fin r) (ht : (atoms t).right out.2 out.1 ≠ 0)
    (hleak : atomPair K (atoms t) ∉ cellSpace K out) :
    ∃ s : Fin r, s ≠ t ∧ (atoms s).right out.2 out.1 ≠ 0 ∧ atomPair K (atoms s) ∉ cellSpace K out := by
  classical
  change ¬ (∀ ij jk, ij.1 ≠ out.1 ∨ jk.2 ≠ out.2 → atomPair K (atoms t) ij jk = 0) at hleak
  push Not at hleak
  obtain ⟨ij, jk, hout, htnz⟩ := hleak
  by_contra hn
  have hzero (s : Fin r) (hst : s ≠ t) :
      (atoms s).right out.2 out.1 * atomPair K (atoms s) ij jk = 0 := by
    by_cases hs : (atoms s).right out.2 out.1 = 0
    · simp [hs]
    · have hlocal : atomPair K (atoms s) ∈ cellSpace K out := by
        by_contra hNL
        exact hn ⟨s, hst, hs, hNL⟩
      have hz := show ∀ p q, p.1 ≠ out.1 ∨ q.2 ≠ out.2 → atomPair K (atoms s) p q = 0 from hlocal
      simp [hz ij jk hout]
  have hsum := congrArg (fun p : PairSpace K ↦ p ij jk) (slice_sum atoms h out)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hsum
  rw [Finset.sum_eq_single t (fun s _ hst ↦ hzero s hst) (by simp)] at hsum
  have hout_zero : mmSlice K (out.2, out.1) ij jk = 0 := by
    rcases hout with hi | hk
    · simp [mmSlice, mmEntry, hi]
    · simp [mmSlice, mmEntry, hk]
  rw [hout_zero] at hsum
  exact (mul_ne_zero ht htnz) hsum

/-- The resident pair directions and the output slice contribute separate
dimensions whenever an active term is outside the selected resident set.
The full input pair independence holds in any minimal-length decomposition. -/
theorem cell_dim_ge_residents_add_one {r : ℕ} (atoms : Fin r → Atom K)
    (h : Decomposition atoms) (hli : LinearIndependent K fun s ↦ atomPair K (atoms s))
    (out : Cell) (resident : Finset (Fin r))
    (hresident : ∀ s ∈ resident, atomPair K (atoms s) ∈ cellSpace K out)
    (foreign : Fin r) (hforeign : foreign ∉ resident)
    (hactive : (atoms foreign).right out.2 out.1 ≠ 0) :
    resident.card + 1 ≤ Module.finrank K (inCell K atoms out) := by
  classical
  let pair := fun s ↦ atomPair K (atoms s)
  let P := Submodule.span K (Set.range pair)
  let localPairs : resident → PairSpace K := fun t ↦ pair t
  let G := Submodule.span K (Set.range localPairs)
  let slice := mmSlice K (out.2, out.1)
  let basis := Module.Basis.span hli
  obtain ⟨C, hCompl⟩ := P.exists_isCompl
  let f := (basis.coord foreign).comp (P.projectionOnto C hCompl)
  have hread (s : Fin r) : f (pair s) = if s = foreign then 1 else 0 := by
    change basis.coord foreign (P.projectionOnto C hCompl (pair s)) = _
    have he : P.projectionOnto C hCompl (pair s) = basis s := by
      have hb : (basis s : PairSpace K) = pair s := Module.Basis.coe_span_apply hli s
      rw [← hb]
      exact Submodule.projectionOnto_apply_left hCompl (basis s)
    rw [he, Module.Basis.coord_apply, Module.Basis.repr_self]
    simp [Finsupp.single_apply]
  have hkill : G ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    change f (pair s) = 0
    have hne : (s : Fin r) ≠ foreign := fun e ↦ hforeign (e ▸ s.property)
    rw [hread, if_neg hne]
  have hfslice : f slice = (atoms foreign).right out.2 out.1 := by
    change f (mmSlice K (out.2, out.1)) = _
    rw [← slice_sum atoms h out, map_sum]
    simp only [map_smul, smul_eq_mul]
    change (∑ s, (atoms s).right out.2 out.1 * f (pair s)) = _
    simp [hread, mul_ite]
  have houtside : slice ∉ G := by
    intro hsg
    have hz : f slice = 0 := hkill hsg
    exact hactive (hfslice.symm.trans hz)
  have hG : G ≤ inCell K atoms out := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    exact ⟨Submodule.subset_span ⟨s, rfl⟩, hresident s s.property⟩
  have hslice : slice ∈ inCell K atoms out := by
    constructor
    · exact mmSliceSpace_le_atomPair_span K atoms h (Submodule.subset_span ⟨_, rfl⟩)
    · change ∀ ij jk, ij.1 ≠ out.1 ∨ jk.2 ≠ out.2 → slice ij jk = 0
      rintro ij jk (hi | hk)
      · simp [slice, mmSlice, mmEntry, hi]
      · simp [slice, mmSlice, mmEntry, hk]
  have hwhole : G ⊔ Submodule.span K {slice} ≤ inCell K atoms out :=
    sup_le hG (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hslice))
  have hl := Submodule.finrank_mono hwhole
  have hind : LinearIndependent K localPairs := hli.comp Subtype.val Subtype.val_injective
  rw [Submodule.finrank_sup_span_singleton houtside, finrank_span_eq_card hind, Fintype.card_coe] at hl
  exact hl

/-- In any exact scheme with independent input pairs, four cells each with two
resident pairs and an additional active term force at least 22 products. -/
theorem length_ge22_of_four_resident_cells {r : ℕ} (atoms : Fin r → Atom K)
    (h : Decomposition atoms) (hli : LinearIndependent K fun s ↦ atomPair K (atoms s))
    (lower : RectRankGe K 2 2 11) (marked : Finset Cell) (hc : 4 ≤ marked.card)
    (hlocal : ∀ out ∈ marked, ∃ resident : Finset (Fin r), 2 ≤ resident.card ∧
      (∀ s ∈ resident, atomPair K (atoms s) ∈ cellSpace K out) ∧
      ∃ t : Fin r, t ∉ resident ∧ (atoms t).right out.2 out.1 ≠ 0) : 22 ≤ r := by
  apply atoms_ge22_of_four_marked K atoms h lower marked hc
  intro out hm
  obtain ⟨S, hS, hres, t, ht, hn⟩ := hlocal out hm
  exact (Nat.add_le_add_right hS 1).trans
    (cell_dim_ge_residents_add_one atoms h hli out S hres t ht hn)

end Rank22.ResidentPairs

#print axioms Rank22.ResidentPairs.exists_second_leak
#print axioms Rank22.ResidentPairs.cell_dim_ge_residents_add_one
#print axioms Rank22.ResidentPairs.length_ge22_of_four_resident_cells
