import Mathlib.LinearAlgebra.Matrix.Rank
import BlockPair

/-! Rank-one block specialization of the projective-direction bound. -/

namespace Rank22.BlockPair

open Matrix

variable {K : Type*} [Field K]

private def leftMatrix {n : ℕ} (u : Fin n → Fin 3 → K) : Matrix (Fin 3) (Fin n) K :=
  fun i t ↦ u t i

private def rightMatrix {n : ℕ} (v : Fin n → Fin 3 → K) : Matrix (Fin n) (Fin 3) K :=
  fun t j ↦ v t j

private theorem weighted_product {n : ℕ} (u v : Fin n → Fin 3 → K) (c : Fin n → K) :
    leftMatrix (fun t ↦ c t • u t) * rightMatrix v =
      ∑ t, c t • vecMulVec (u t) (v t) := by
  ext i j
  simp [leftMatrix, rightMatrix, Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec, mul_assoc]

private theorem selected_span {r : ℕ} (g : Fin r → M3 K) :
    ∃ pick : Fin (Module.finrank K (Submodule.span K (Set.range g))) → Fin r,
      Submodule.span K (Set.range (g ∘ pick)) = Submodule.span K (Set.range g) := by
  letI := Module.Finite.span_of_finite K (Set.finite_range g)
  obtain ⟨w, hw, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range g)
  choose pick hp using hw
  exact ⟨pick, (congrArg (fun f ↦ Submodule.span K (Set.range f)) (funext hp)).trans hspan⟩

/-- Identity in a span of rank-at-most-one matrices forces dimension at least three. -/
theorem local_finrank_ge_three {r : ℕ} (u v : Fin r → Fin 3 → K)
    (hI : (1 : M3 K) ∈ Submodule.span K (Set.range fun t ↦ vecMulVec (u t) (v t))) :
    3 ≤ Module.finrank K (Submodule.span K (Set.range fun t ↦ vecMulVec (u t) (v t))) := by
  obtain ⟨pick, hpick⟩ := selected_span (fun t ↦ vecMulVec (u t) (v t))
  rw [← hpick] at hI
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hI
  have hprod := (weighted_product (u ∘ pick) (v ∘ pick) c).trans hc
  have hrank := (rank_mul_le_left
    (leftMatrix (fun t ↦ c t • u (pick t))) (rightMatrix (v ∘ pick))).trans
    (rank_le_width (leftMatrix (fun t ↦ c t • u (pick t))))
  change leftMatrix (fun t ↦ c t • u (pick t)) * rightMatrix (v ∘ pick) = 1 at hprod
  rw [hprod, Matrix.rank_one, Fintype.card_fin] at hrank
  exact hrank

/-- At dimension three, every rank-one generator lies along one of three
selected basis matrices. The basis is simultaneously diagonalized by factoring
the identity as a product of two mutually inverse matrices. -/
theorem local_axes {r : ℕ} (u v : Fin r → Fin 3 → K)
    (hI : (1 : M3 K) ∈ Submodule.span K (Set.range fun t ↦ vecMulVec (u t) (v t)))
    (hDim : Module.finrank K (Submodule.span K (Set.range fun t ↦ vecMulVec (u t) (v t))) = 3) :
    ∃ pick : Fin 3 → Fin r, ∀ i,
      ∃ (j : Fin 3) (c : K), vecMulVec (u i) (v i) = c • vecMulVec (u (pick j)) (v (pick j)) := by
  classical
  let g := fun t : Fin r ↦ vecMulVec (u t) (v t)
  have hp := selected_span g
  change Module.finrank K (Submodule.span K (Set.range g)) = 3 at hDim
  rw [hDim] at hp
  obtain ⟨pick, hpick⟩ := hp
  change (1 : M3 K) ∈ Submodule.span K (Set.range g) at hI
  rw [← hpick] at hI
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hI
  let A := leftMatrix (fun t ↦ c t • u (pick t))
  let B := rightMatrix (v ∘ pick)
  have hAB : A * B = 1 := (weighted_product (u ∘ pick) (v ∘ pick) c).trans hc
  have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
  have hcNZ (s : Fin 3) : c s ≠ 0 := by
    intro hcs
    have h := congrArg (fun Q : M3 K ↦ Q s s) hBA
    simp [A, B, leftMatrix, rightMatrix, Matrix.mul_apply, hcs] at h
  refine ⟨pick, ?_⟩
  intro i
  have hi : g i ∈ Submodule.span K (Set.range (g ∘ pick)) := by
    rw [hpick]
    exact Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hi
  let z := fun s ↦ b s / c s
  have hz (s : Fin 3) : c s * z s = b s := by
    simp [z, div_eq_mul_inv, mul_left_comm (c s), hcNZ s]
  have hA : A * diagonal z = leftMatrix (fun s ↦ b s • u (pick s)) := by
    ext a s
    rw [Matrix.mul_diagonal]
    change c s * u (pick s) a * z s = b s * u (pick s) a
    rw [mul_right_comm, hz]
  have hrep : A * diagonal z * B = g i :=
    hA ▸ (weighted_product (u ∘ pick) (v ∘ pick) b).trans hb
  have hdiag : B * g i * A = diagonal z := by
    rw [← hrep]
    calc
      B * (A * diagonal z * B) * A = (B * A) * diagonal z * (B * A) := by simp only [mul_assoc]
      _ = _ := by simp [hBA]
  have hl := (rank_mul_le_left (B * g i) A).trans (rank_mul_le_right B (g i))
  rw [hdiag, Matrix.rank_diagonal] at hl
  have hcard := hl.trans (rank_vecMulVec_le (u i) (v i))
  by_cases hex : ∃ j, z j ≠ 0
  · obtain ⟨j, hj⟩ := hex
    have hone := Fintype.card_le_one_iff.mp hcard
    have hzero (s : Fin 3) (hs : s ≠ j) : b s = 0 := by
      have hzs : z s = 0 := by
        by_contra hn
        exact hs (congrArg Subtype.val (hone ⟨s, hn⟩ ⟨j, hj⟩))
      simpa [hzs] using (hz s).symm
    refine ⟨j, b j, ?_⟩
    change g i = b j • (g ∘ pick) j
    rw [← hb]
    exact Finset.sum_eq_single j (fun s _ hs ↦ by rw [hzero s hs, zero_smul]) (by simp)
  · have hzero (s : Fin 3) : b s = 0 := by
      have hzs : z s = 0 := by by_contra hn; exact hex ⟨s, hn⟩
      simpa [hzs] using (hz s).symm
    refine ⟨0, 0, ?_⟩
    change g i = 0 • (g ∘ pick) 0
    simp [← hb, hzero]

/-- A difference of two rank-at-most-one matrices cannot be a nonzero scalar
identity in dimension three. -/
theorem equal_of_sub_rankOne_eq_scalar {a c : K} (u v x y : Fin 3 → K)
    (h : vecMulVec u v - c • vecMulVec x y = a • (1 : M3 K)) :
    vecMulVec u v = c • vecMulVec x y := by
  classical
  let ul : Fin 2 → Fin 3 → K := fun t ↦ if t = 0 then u else x
  let vr : Fin 2 → Fin 3 → K := fun t ↦ if t = 0 then v else y
  let b : Fin 2 → K := fun t ↦ if t = 0 then 1 else -c
  have hprod : leftMatrix (fun t ↦ b t • ul t) * rightMatrix vr = a • (1 : M3 K) := by
    rw [weighted_product]
    simpa [ul, vr, b, Fin.sum_univ_two, sub_eq_add_neg] using h
  have hrank := (rank_mul_le_left (leftMatrix (fun t ↦ b t • ul t)) (rightMatrix vr)).trans
    (rank_le_width (leftMatrix (fun t ↦ b t • ul t)))
  rw [hprod, Matrix.smul_one_eq_diagonal, Matrix.rank_diagonal] at hrank
  have az : a = 0 := by
    by_contra hn
    simp [hn] at hrank
  exact sub_eq_zero.mp (by simpa [az] using h)

/-- A distinguished block and `m` remaining blocks. -/
abbrev Blocks (K : Type*) (m : ℕ) := M3 K × (Fin m → M3 K)

def blockPair {m : ℕ} (u v : Option (Fin m) → Fin 3 → K) : Blocks K m :=
  (vecMulVec (u none) (v none), fun j ↦ vecMulVec (u (some j)) (v (some j)))

def tailScalars (K : Type*) [Field K] (m : ℕ) : (Fin m → K) →ₗ[K] Blocks K m where
  toFun c := (0, fun j ↦ c j • (1 : M3 K))
  map_add' _ _ := Prod.ext (by simp) (funext fun _ ↦ add_smul _ _ _)
  map_smul' _ _ := Prod.ext (by simp) (funext fun _ ↦ mul_smul _ _ _)

private theorem tailScalars_injective (m : ℕ) : Function.Injective (tailScalars K m) := by
  intro a b hab
  funext j
  have h := congrArg (fun X : Blocks K m ↦ X.2 j 0 0) hab
  simpa [tailScalars, Matrix.smul_apply] using h

/-- If rank-one block tuples generate the independent scalar directions in
all `m+1` blocks and there are at least two blocks, their span has dimension
at least `m+4`. -/
theorem block_span_ge {m r : ℕ} (hm : 0 < m)
    (u v : Fin r → Option (Fin m) → Fin 3 → K)
    (hdistinguished : ((1 : M3 K), (0 : Fin m → M3 K)) ∈
      Submodule.span K (Set.range fun t ↦ blockPair (u t) (v t)))
    (htail : LinearMap.range (tailScalars K m) ≤
      Submodule.span K (Set.range fun t ↦ blockPair (u t) (v t))) :
    m + 4 ≤ Module.finrank K (Submodule.span K (Set.range fun t ↦ blockPair (u t) (v t))) := by
  let pairs := fun t ↦ blockPair (u t) (v t)
  let P := Submodule.span K (Set.range pairs)
  let projection := LinearMap.fst K (M3 K) (Fin m → M3 K)
  let scalars := LinearMap.range (tailScalars K m)
  have hdim : Module.finrank K scalars = m := by
    change Module.finrank K (LinearMap.range (tailScalars K m)) = m
    rw [LinearMap.finrank_range_of_inj (tailScalars_injective m), Module.finrank_pi, Fintype.card_fin]
  have hker : scalars ≤ LinearMap.ker projection := by
    rintro _ ⟨c, rfl⟩
    rfl
  have hprojection : P.map projection = Submodule.span K
      (Set.range fun t ↦ vecMulVec (u t none) (v t none)) := by
    change (Submodule.span K (Set.range pairs)).map projection = _
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  have hI : (1 : M3 K) ∈ P.map projection :=
    Submodule.mem_map.mpr ⟨(1, 0), hdistinguished, rfl⟩
  rw [hprojection] at hI
  have lb := local_finrank_ge_three (fun t ↦ u t none) (fun t ↦ v t none) hI
  rw [← hprojection] at lb
  have axes (h : Module.finrank K (P.map projection) = 3) :
      ∃ pick : Fin 3 → Fin r, ∀ i, ∃ (j : Fin 3) (c : K),
        projection (pairs i) = c • projection (pairs (pick j)) := by
    rw [hprojection] at h
    exact local_axes (fun t ↦ u t none) (fun t ↦ v t none) hI h
  have separates (i j : Fin r) (c : K) (h : pairs i - c • pairs j ∈ scalars) :
      pairs i = c • pairs j := by
    obtain ⟨a, ha⟩ := h
    apply Prod.ext
    · have hf := congrArg Prod.fst ha
      exact sub_eq_zero.mp hf.symm
    · funext b
      have hb := congrArg (fun Y : Blocks K m ↦ Y.2 b) ha
      exact equal_of_sub_rankOne_eq_scalar (u i (some b)) (v i (some b))
        (u j (some b)) (v j (some b)) hb.symm
  have result := finrank_add_four_of_projection pairs projection scalars
    (by simpa [hdim] using hm) htail hker lb axes separates
  simpa only [hdim] using result

end Rank22.BlockPair

#print axioms Rank22.BlockPair.local_finrank_ge_three
#print axioms Rank22.BlockPair.local_axes
#print axioms Rank22.BlockPair.equal_of_sub_rankOne_eq_scalar
#print axioms Rank22.BlockPair.block_span_ge
