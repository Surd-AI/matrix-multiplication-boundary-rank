import SplitInnerSkewLower

/-!
# Nine products for the two-dimensional symmetric output restriction

Surd AI. GPT-6.2 Astra verified the Koszul lower bound with three inner channels.
-/

namespace Rank22.SymmetricTwoKoszul

open SplitInnerSkew (koszulFlattening koszul_rank_le_twice_length)

abbrev InputIndex := Fin 3 × Fin 2
private abbrev Flat := Fin 3 × InputIndex

/-- The ordered symmetric slices `E00`, `E01 + E10`, and `E11`. -/
def symmetricSlice (k : Fin 3) (a b : Fin 2) : ℤ :=
  if k = 0 then (if a = 0 ∧ b = 0 then 1 else 0)
  else if k = 1 then (if a = b then 0 else 1)
  else (if a = 1 ∧ b = 1 then 1 else 0)

def symmetricTensorZ (i j : InputIndex) (k : Fin 3) : ℤ :=
  if i.1 = j.1 then symmetricSlice k i.2 j.2 else 0

private def flattenIndex (k : Fin 3) (a : Fin 2) : Fin 6 :=
  ⟨2 * k.val + a.val, by omega⟩

private def blockInverse : Matrix (Fin 6) (Fin 6) ℤ := !![
  0, 0, -1, 0, 0, 0;
  0, 0, 0, 0, -1, 0;
  1, 0, 0, -1, 0, 0;
  0, 0, 1, 0, 0, -1;
  0, 1, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0]

private def inverseZ : Matrix Flat Flat ℤ := fun x y ↦
  if x.2.1 = y.2.1 then blockInverse (flattenIndex x.1 x.2.2) (flattenIndex y.1 y.2.2) else 0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
private theorem inverse_check : ∀ x y : Flat,
    (inverseZ * koszulFlattening ℤ symmetricTensorZ) x y = if x = y then 1 else 0 := by decide

variable (K : Type*) [Field K]

private theorem symmetric_flat_rank :
    18 ≤ (koszulFlattening K (fun i j k ↦ (symmetricTensorZ i j k : K))).rank := by
  classical
  let F := koszulFlattening K (fun i j k ↦ (symmetricTensorZ i j k : K))
  let B := inverseZ.map (Int.castRingHom K)
  have hprod : B * F = 1 := by
    funext x y
    have h := congrArg (fun z : ℤ ↦ (z : K)) (inverse_check x y)
    simpa [B, F, koszulFlattening, Matrix.mul_apply, Matrix.one_apply, apply_ite] using h
  have h := Matrix.rank_mul_le_right B F
  rw [hprod, Matrix.rank_one] at h
  simpa [F, Fintype.card_prod] using h

/-- With identity channel form the symmetric tensor needs at least nine
ordered products, over every field. -/
theorem symmetric_length_ge_nine_identity {r : ℕ} (u v : Fin r → InputIndex → K)
    (w : Fin r → Fin 3 → K)
    (exactTensor : ∀ i j k, (∑ s, u s i * v s j * w s k) = (symmetricTensorZ i j k : K)) :
    9 ≤ r := by
  have lower := symmetric_flat_rank K
  have upper := koszul_rank_le_twice_length K _ u v w exactTensor
  omega

/-- A nonsingular channel form gives the same ordered lower bound. Its
left inverse is explicit, and no assumption on the characteristic is needed. -/
theorem symmetric_length_ge_nine {r : ℕ} (J inverse : Matrix (Fin 3) (Fin 3) K)
    (invertible : inverse * J = 1) (u v : Fin r → InputIndex → K) (w : Fin r → Fin 3 → K)
    (exactTensor : ∀ i j k, (∑ s, u s i * v s j * w s k) =
      J i.1 j.1 * (symmetricSlice k i.2 j.2 : K)) : 9 ≤ r := by
  let us : Fin r → InputIndex → K := fun s i ↦ ∑ e, inverse i.1 e * u s (e,i.2)
  apply symmetric_length_ge_nine_identity K us v w
  intro i j k
  calc
    _ = ∑ e, inverse i.1 e * (∑ s, u s (e,i.2) * v s j * w s k) := by
      simp only [us, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = (inverse * J) i.1 j.1 * (symmetricSlice k i.2 j.2 : K) := by
      rw [Matrix.mul_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      rw [exactTensor]
      ring
    _ = (symmetricTensorZ i j k : K) := by
      rw [invertible]
      by_cases h : i.1 = j.1 <;> simp [Matrix.one_apply, symmetricTensorZ, h]

end Rank22.SymmetricTwoKoszul

#print axioms Rank22.SymmetricTwoKoszul.symmetric_length_ge_nine_identity
#print axioms Rank22.SymmetricTwoKoszul.symmetric_length_ge_nine
