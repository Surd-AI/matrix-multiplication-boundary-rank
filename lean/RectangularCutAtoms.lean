import RectangularCut
import BlockPairMatrix
import SimpleSliceSupport

/-! Coordinate rectangular cuts of the exact 3×3 matrix multiplication tensor. -/

namespace Rank22.RectangularCut

open PairQuotient

variable (K : Type*) [Field K]

/-- The pair coordinates of an output cell `(i,k)` form one matrix block. -/
def cellSpace (cell : Cell) : Submodule K (PairSpace K) where
  carrier := {p | ∀ ij jk, ij.1 ≠ cell.1 ∨ jk.2 ≠ cell.2 → p ij jk = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hp hq ij jk h := by simp [Matrix.add_apply, hp ij jk h, hq ij jk h]
  smul_mem' c _ hp ij jk h := by simp [Matrix.smul_apply, hp ij jk h]

def cellRead (cell : Cell) : PairSpace K →ₗ[K] M3 K where
  toFun p j j' := p (cell.1, j) (j', cell.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def atomPairSpan {r : ℕ} (atoms : Fin r → Atom K) : Submodule K (PairSpace K) :=
  Submodule.span K (Set.range fun t ↦ atomPair K (atoms t))

def inCell {r : ℕ} (atoms : Fin r → Atom K) (cell : Cell) : Submodule K (PairSpace K) :=
  atomPairSpan K atoms ⊓ cellSpace K cell

private theorem cell_mem_iff (cell : Cell) (p : PairSpace K) :
    p ∈ cellSpace K cell ↔
      ∀ ij jk, ij.1 ≠ cell.1 ∨ jk.2 ≠ cell.2 → p ij jk = 0 := Iff.rfl

private theorem cellRead_inj (cell : Cell) :
    Function.Injective ((cellRead K cell).comp (cellSpace K cell).subtype) := by
  intro p q hpq
  apply Subtype.ext
  funext ij jk
  rcases ij with ⟨i,j⟩
  rcases jk with ⟨j',k⟩
  by_cases hi : i = cell.1
  · by_cases hk : k = cell.2
    · subst i
      subst k
      exact congrArg (fun x : M3 K ↦ x j j') hpq
    · rw [(cell_mem_iff K cell p).mp p.property _ _ (Or.inr hk),
          (cell_mem_iff K cell q).mp q.property _ _ (Or.inr hk)]
  · rw [(cell_mem_iff K cell p).mp p.property _ _ (Or.inl hi),
        (cell_mem_iff K cell q).mp q.property _ _ (Or.inl hi)]

private theorem cellRead_kill {cell other : Cell} (h : cell ≠ other) :
    cellSpace K other ≤ LinearMap.ker (cellRead K cell) := by
  intro p hp
  change cellRead K cell p = 0
  funext j j'
  have hne : cell.1 ≠ other.1 ∨ cell.2 ≠ other.2 := by
    by_contra hn
    push Not at hn
    exact h (Prod.ext hn.1 hn.2)
  exact (cell_mem_iff K other p).mp hp _ _ hne

theorem inCell_dim_ge_one {r : ℕ} (atoms : Fin r → Atom K)
    (h : Decomposition atoms) (cell : Cell) :
    1 ≤ Module.finrank K (inCell K atoms cell) := by
  let slice := mmSlice K (cell.2, cell.1)
  have hm : slice ∈ inCell K atoms cell := by
    constructor
    · exact mmSliceSpace_le_atomPair_span K atoms h (Submodule.subset_span ⟨_, rfl⟩)
    · apply (cell_mem_iff K cell slice).mpr
      intro ij jk hj
      rcases hj with hi | hk
      · simp [slice, mmSlice, mmEntry, hi]
      · simp [slice, mmSlice, mmEntry, hk]
  have hn : slice ≠ 0 := by
    intro hz
    have ht := congrArg (fun x : PairSpace K ↦ x (cell.1, 0) (0, cell.2)) hz
    simp [slice, mmSlice, mmEntry] at ht
  have hle : Submodule.span K {slice} ≤ inCell K atoms cell :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hm)
  rw [← finrank_span_singleton (K := K) hn]
  exact Submodule.finrank_mono hle

def rectangleCells {a b : ℕ} (rows : Fin a ↪ Fin 3) (cols : Fin b ↪ Fin 3) : Finset Cell :=
  (Finset.univ.map rows).product (Finset.univ.map cols)

def rectangleProjection {a b : ℕ} (rows : Fin a ↪ Fin 3) (cols : Fin b ↪ Fin 3) :
    PairSpace K →ₗ[K] RectPairSpace K a b where
  toFun p ij jk := p (rows ij.1, ij.2) (jk.1, cols jk.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rectangleOutside {a b : ℕ} (rows : Fin a ↪ Fin 3) (cols : Fin b ↪ Fin 3) : Finset Cell :=
  Finset.univ \ rectangleCells rows cols

def markedOutside {a b : ℕ} (rows : Fin a ↪ Fin 3) (cols : Fin b ↪ Fin 3)
    (marked : Finset Cell) : Finset Cell :=
  marked.filter fun c ↦ c ∉ rectangleCells rows cols

/-- The rectangular lower bound plus the sum of outside block intersection
dimensions. This version takes the original exact atoms as input. -/
theorem atoms_ge_rect_add_outside_dims {a b ell r : ℕ} (atoms : Fin r → Atom K)
    (h : Decomposition atoms) (rows : Fin a ↪ Fin 3) (cols : Fin b ↪ Fin 3)
    (lower : RectRankGe K a b ell) :
    ell + (∑ cell ∈ rectangleOutside rows cols, Module.finrank K (inCell K atoms cell)) ≤ r := by
  classical
  let pairs := fun t ↦ atomPair K (atoms t)
  let proj := rectangleProjection K rows cols
  let u : Fin r → Matrix (Fin a) (Fin 3) K := fun t i j ↦ (atoms t).left (rows i) j
  let v : Fin r → Matrix (Fin 3) (Fin b) K := fun t j k ↦ (atoms t).middle j (cols k)
  let outside := rectangleOutside rows cols
  have hmap : (atomPairSpan K atoms).map proj =
      Submodule.span K (Set.range fun t ↦ pairVector K (u t) (v t)) := by
    rw [atomPairSpan, Submodule.map_span, ← Set.range_comp]
    rfl
  have hspan : rectSliceSpace K a b ≤ (atomPairSpan K atoms).map proj := by
    rw [rectSliceSpace, Submodule.span_le]
    rintro _ ⟨out, rfl⟩
    refine Submodule.mem_map.mpr ⟨mmSlice K (cols out.1, rows out.2), ?_, ?_⟩
    · exact mmSliceSpace_le_atomPair_span K atoms h (Submodule.subset_span ⟨_, rfl⟩)
    · funext ij jk
      simp [proj, rectangleProjection, mmSlice, mmEntry, rectSlice, cols.injective.eq_iff,
        rows.injective.eq_iff]
  have hlower := rect_rank_le_pair_span K lower u v (hmap ▸ hspan)
  rw [← hmap] at hlower
  let blocks (cell : outside) := inCell K atoms cell
  have hblock_out (cell : outside) : blocks cell ≤ LinearMap.ker proj := by
    intro p hp
    change proj p = 0
    funext ij jk
    have hne : rows ij.1 ≠ cell.val.1 ∨ cols jk.2 ≠ cell.val.2 := by
      by_contra hn
      push Not at hn
      have hmem : (rows ij.1, cols jk.2) ∈ rectangleCells rows cols := by simp [rectangleCells]
      have heq : (rows ij.1, cols jk.2) = cell.val := Prod.ext hn.1 hn.2
      exact (Finset.mem_sdiff.mp cell.property).2 (heq ▸ hmem)
    exact (cell_mem_iff K cell p).mp hp.2 _ _ hne
  have hsep (cell other : outside) (hc : cell ≠ other) :
      blocks other ≤ LinearMap.ker (cellRead K cell) :=
    fun _ hp ↦ cellRead_kill K (fun he ↦ hc (Subtype.ext he)) hp.2
  have hinj (cell : outside) :
      Function.Injective ((cellRead K cell).comp (blocks cell).subtype) := by
    intro p q he
    have hp : (p : PairSpace K) ∈ cellSpace K cell := p.property.2
    have hq : (q : PairSpace K) ∈ cellSpace K cell := q.property.2
    have h' : (⟨p, hp⟩ : cellSpace K cell) = ⟨q, hq⟩ := cellRead_inj K cell he
    exact Subtype.ext (congrArg (fun t : cellSpace K cell ↦ (t : PairSpace K)) h')
  have hb := length_ge_image_add_block_dims pairs proj blocks (fun cell ↦ cellRead K cell)
    (fun _ _ hp ↦ hp.1) hblock_out hsep hinj hlower
  change ell + (∑ cell : outside, Module.finrank K (inCell K atoms cell)) ≤ r at hb
  rw [Finset.sum_coe_sort outside (fun cell ↦ Module.finrank K (inCell K atoms cell))] at hb
  exact hb

theorem atoms_ge_rect_marked {a b ell r : ℕ} (atoms : Fin r → Atom K) (h : Decomposition atoms)
    (rows : Fin a ↪ Fin 3) (cols : Fin b ↪ Fin 3) (lower : RectRankGe K a b ell)
    (marked : Finset Cell) (hm : ∀ cell ∈ marked, 3 ≤ Module.finrank K (inCell K atoms cell)) :
    ell + (9 - a * b) + 2 * (markedOutside rows cols marked).card ≤ r := by
  classical
  have hdim (cell : Cell) : 1 + (if cell ∈ marked then 2 else 0) ≤
      Module.finrank K (inCell K atoms cell) := by
    split_ifs with hi
    · exact hm cell hi
    · exact inCell_dim_ge_one K atoms h cell
  have hsum := Finset.sum_le_sum fun cell (_ : cell ∈ rectangleOutside rows cols) ↦ hdim cell
  have hcard : (rectangleOutside rows cols).card = 9 - a * b := by
    rw [rectangleOutside, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [rectangleCells, Fintype.card_prod]
  have hfilter : (rectangleOutside rows cols).filter (fun c ↦ c ∈ marked) =
      markedOutside rows cols marked := by
    ext cell
    simp [rectangleOutside, markedOutside, and_comm]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, hcard] at hsum
  have hb := atoms_ge_rect_add_outside_dims K atoms h rows cols lower
  calc
    _ = ell + ((9 - a * b) + (markedOutside rows cols marked).card * 2) := by
      rw [Nat.add_assoc, Nat.mul_comm 2]
    _ ≤ _ := Nat.add_le_add_left hsum ell
    _ ≤ r := hb

def oneRow (i : Fin 3) : Fin 1 ↪ Fin 3 :=
  ⟨fun _ ↦ i, fun {_ _} _ ↦ Subsingleton.elim _ _⟩

private theorem outside_two_shape :
    ∀ omitted cell : Cell, cell ∉ rectangleCells omitted.1.succAboveEmb omitted.2.succAboveEmb ↔
      cell.1 = omitted.1 ∨ cell.2 = omitted.2 := by decide

private theorem outside_one_shape :
    ∀ (row : Fin 3) (cell : Cell),
      cell ∉ rectangleCells (oneRow row) (Function.Embedding.refl (Fin 3)) ↔ cell.1 ≠ row := by
  decide

private theorem outside_two {omitted : Cell} {marked : Finset Cell} :
    markedOutside omitted.1.succAboveEmb omitted.2.succAboveEmb marked =
      outsideTwoByTwo omitted marked := by
  ext cell
  simp only [markedOutside, outsideTwoByTwo, Finset.mem_filter, outside_two_shape]

private theorem outside_one {row : Fin 3} {marked : Finset Cell} :
    markedOutside (oneRow row) (Function.Embedding.refl (Fin 3)) marked = outsideRow row marked := by
  ext cell
  simp only [markedOutside, outsideRow, Finset.mem_filter, outside_one_shape]

theorem atoms_ge22_of_four_marked {r : ℕ} (atoms : Fin r → Atom K) (h : Decomposition atoms)
    (lower : RectRankGe K 2 2 11) (marked : Finset Cell) (hc : 4 ≤ marked.card)
    (hm : ∀ c ∈ marked, 3 ≤ Module.finrank K (inCell K atoms c)) : 22 ≤ r := by
  apply length_ge22_of_four_simple marked hc
  intro omitted
  simpa only [outside_two] using atoms_ge_rect_marked K atoms h
    omitted.1.succAboveEmb omitted.2.succAboveEmb lower marked hm

theorem atoms_ge22_of_three_nonpermutation {r : ℕ} (atoms : Fin r → Atom K) (h : Decomposition atoms)
    (lower : RectRankGe K 2 2 11) (marked : Finset Cell) (hc : marked.card = 3)
    (hn : (marked.image Prod.fst).card < 3 ∨ (marked.image Prod.snd).card < 3)
    (hm : ∀ c ∈ marked, 3 ≤ Module.finrank K (inCell K atoms c)) : 22 ≤ r := by
  apply length_ge22_of_three_nonpermutation marked hc hn
  intro omitted
  simpa only [outside_two] using atoms_ge_rect_marked K atoms h
    omitted.1.succAboveEmb omitted.2.succAboveEmb lower marked hm

theorem atoms_ge23_of_five_marked {r : ℕ} (atoms : Fin r → Atom K) (h : Decomposition atoms)
    (marked : Finset Cell) (hc : 5 ≤ marked.card)
    (hm : ∀ c ∈ marked, 3 ≤ Module.finrank K (inCell K atoms c)) : 23 ≤ r := by
  apply length_ge23_of_five_simple marked hc
  intro row
  simpa only [outside_one] using atoms_ge_rect_marked K atoms h (oneRow row)
    (Function.Embedding.refl _) (row_rank_ge_nine K) marked hm

noncomputable def activeAtoms {r : ℕ} (atoms : Fin r → Atom K) (cell : Cell) : Finset (Fin r) := by
  classical
  exact Finset.univ.filter (fun t ↦ (atoms t).right cell.2 cell.1 ≠ 0)

private theorem mem_activeAtoms {r : ℕ} (atoms : Fin r → Atom K) (cell : Cell) (t : Fin r) :
    t ∈ activeAtoms K atoms cell ↔ (atoms t).right cell.2 cell.1 ≠ 0 := by
  classical
  simp [activeAtoms]

/-- An output hit by exactly three products supplies three dimensions of
the original pair span supported on that block alone. -/
theorem inCell_dim_ge_three_of_simple {r : ℕ} (atoms : Fin r → Atom K) (h : Decomposition atoms)
    (cell : Cell) (hs : (activeAtoms K atoms cell).card = 3) :
    3 ≤ Module.finrank K (inCell K atoms cell) := by
  classical
  let active := activeAtoms K atoms cell
  let w : active → K := fun t ↦ (atoms t).right cell.2 cell.1
  have wNZ (t : active) : w t ≠ 0 := (mem_activeAtoms K atoms cell t).mp t.property
  have helem : SimpleSliceSupport.IsElementarySlice
      (fun (t : active) i j ↦ w t * (atoms t).left i j)
      (fun t j k ↦ (atoms t).middle j k) cell.1 cell.2 := by
    intro i j j' k
    change (∑ t : active, (atoms t).right cell.2 cell.1 * (atoms t).left i j * (atoms t).middle j' k)
      = _
    rw [Finset.sum_coe_sort active
      (fun t ↦ (atoms t).right cell.2 cell.1 * (atoms t).left i j * (atoms t).middle j' k)]
    have hsum :
        (∑ t ∈ active, (atoms t).right cell.2 cell.1 * (atoms t).left i j * (atoms t).middle j' k)
          = ∑ t, (atoms t).right cell.2 cell.1 * (atoms t).left i j * (atoms t).middle j' k :=
      Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ by
        have hw : (atoms t).right cell.2 cell.1 = 0 := by
          by_contra hn
          exact ht ((mem_activeAtoms K atoms cell t).mpr hn)
        simp [hw]
    rw [hsum]
    simpa [Rank22.entry, mmEntry, mul_left_comm, mul_comm, mul_assoc, and_left_comm, and_comm]
      using h i j j' k cell.2 cell.1
  have hcard : Fintype.card (Fin 3) = Fintype.card active := by simp [active, hs]
  obtain ⟨left_local, right_local⟩ := SimpleSliceSupport.support_weighted w wNZ hcard helem
  let e : Fin 3 ≃ active := (active.equivFinOfCardEq hs).symm
  let u : Fin 3 → Fin 3 → K := fun t j ↦ (atoms (e t)).left cell.1 j
  let v : Fin 3 → Fin 3 → K := fun t j ↦ (atoms (e t)).middle j cell.2
  have hrep : (∑ t, w (e t) • Matrix.vecMulVec (u t) (v t)) = (1 : M3 K) := by
    ext j j'
    rw [Matrix.sum_apply]
    change (∑ t : Fin 3, w (e t) * ((atoms (e t)).left cell.1 j *
      (atoms (e t)).middle j' cell.2)) = _
    rw [e.sum_comp (fun t ↦ w t * ((atoms t).left cell.1 j * (atoms t).middle j' cell.2))]
    simpa [Matrix.one_apply, mul_assoc] using helem cell.1 j j' cell.2
  have hi : (1 : M3 K) ∈ Submodule.span K (Set.range fun t ↦ Matrix.vecMulVec (u t) (v t)) := by
    rw [← hrep]
    exact Submodule.sum_mem _ fun t _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have included : Submodule.span K (Set.range fun t ↦ Matrix.vecMulVec (u t) (v t)) ≤
      (inCell K atoms cell).map (cellRead K cell) := by
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    refine Submodule.mem_map.mpr ⟨atomPair K (atoms (e t)), ?_, rfl⟩
    constructor
    · exact Submodule.subset_span ⟨e t, rfl⟩
    · apply (cell_mem_iff K cell _).mpr
      intro ij jk hne
      rcases hne with hleft | hright
      · simp [atomPair, left_local (e t) _ _ hleft]
      · simp [atomPair, right_local (e t) _ _ hright]
  exact ((BlockPair.local_finrank_ge_three u v hi).trans
    (Submodule.finrank_mono included)).trans (Submodule.finrank_map_le _ _)

theorem atoms_ge22_of_four_simple {r : ℕ} (atoms : Fin r → Atom K) (h : Decomposition atoms)
    (lower : RectRankGe K 2 2 11) (simple : Finset Cell) (hc : 4 ≤ simple.card)
    (hs : ∀ c ∈ simple, (activeAtoms K atoms c).card = 3) : 22 ≤ r :=
  atoms_ge22_of_four_marked K atoms h lower simple hc fun c hc' ↦
    inCell_dim_ge_three_of_simple K atoms h c (hs c hc')

theorem atoms_ge22_of_three_nonpermutation_simple {r : ℕ} (atoms : Fin r → Atom K)
    (h : Decomposition atoms) (lower : RectRankGe K 2 2 11) (simple : Finset Cell)
    (hc : simple.card = 3) (hn : (simple.image Prod.fst).card < 3 ∨
      (simple.image Prod.snd).card < 3)
    (hs : ∀ c ∈ simple, (activeAtoms K atoms c).card = 3) : 22 ≤ r :=
  atoms_ge22_of_three_nonpermutation K atoms h lower simple hc hn fun c hc' ↦
    inCell_dim_ge_three_of_simple K atoms h c (hs c hc')

/-- Five exactly-three-product outputs force an exact decomposition to use
at least 23 products. No external rectangular rank hypothesis is needed. -/
theorem atoms_ge23_of_five_simple {r : ℕ} (atoms : Fin r → Atom K) (h : Decomposition atoms)
    (simple : Finset Cell) (hc : 5 ≤ simple.card)
    (hs : ∀ c ∈ simple, (activeAtoms K atoms c).card = 3) : 23 ≤ r :=
  atoms_ge23_of_five_marked K atoms h simple hc fun c hc' ↦
    inCell_dim_ge_three_of_simple K atoms h c (hs c hc')

end Rank22.RectangularCut

#print axioms Rank22.RectangularCut.atoms_ge_rect_add_outside_dims
#print axioms Rank22.RectangularCut.atoms_ge_rect_marked
#print axioms Rank22.RectangularCut.atoms_ge22_of_four_marked
#print axioms Rank22.RectangularCut.atoms_ge22_of_three_nonpermutation
#print axioms Rank22.RectangularCut.atoms_ge23_of_five_marked
#print axioms Rank22.RectangularCut.inCell_dim_ge_three_of_simple
#print axioms Rank22.RectangularCut.atoms_ge22_of_four_simple
#print axioms Rank22.RectangularCut.atoms_ge22_of_three_nonpermutation_simple
#print axioms Rank22.RectangularCut.atoms_ge23_of_five_simple
