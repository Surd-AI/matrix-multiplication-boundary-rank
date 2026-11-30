import SplitTwoActiveCertificateData

/-! Exact exhaustion of the 48 two-active observation cells.
Surd AI. GPT-6.2 Astra formalized the certificate replay. -/

namespace Rank22.SplitTwoActiveCertificates

open Rank22.SplitSquareData Rank22.SplitSquareProjection

def pairKind (c : Cell) : Fin 3 := ⟨c.val / 16, by omega⟩

def mode (c : Cell) (br : Branch) (i : Fin 3) : Fin 3 := branchModes (pairKind c) br i

def shape (c : Cell) (i : Fin 3) : ℤ × ℤ :=
  let left : Fin 3 := (![0, 0, 1] : Fin 3 → Fin 3) (pairKind c)
  let index : Fin 4 := if i = left then ⟨(c.val / 4) % 4, by omega⟩ else ⟨c.val % 4, by omega⟩
  (![ (1,0), (0,1), (1,1), (1,-1) ] : Fin 4 → ℤ × ℤ) index

def activeEquations (c : Cell) (i : Fin 3) : List Row9 :=
  let (u, v) := shape c i
  [v • blockObservation i 0-u • blockObservation i 1,
    v • blockObservation i 2-u • blockObservation i 3]

def branchEquations (c : Cell) (br : Branch) : Equations :=
  let active := (List.finRange 3).flatMap fun i ↦
    if mode c br i = 0 then activeEquations c i else []
  let inactive := (List.finRange 3).flatMap fun i ↦
    if mode c br i = 1 then [blockEll i] else
      if mode c br i = 2 then List.ofFn (blockObservation i) else []
  fun k ↦ ((active ++ inactive)[k.val]?).getD 0

/-- A point in the closed linear cell, with the active blocks actually nonzero. -/
def Fits (c : Cell) (br : Branch) (x : Input) : Prop :=
  (∀ k, evaluate (branchEquations c br k) x = 0) ∧
  (∀ i, mode c br i = 0 → evaluate (blockEll i) x ≠ 0 ∧
    ∃ j, evaluate (blockObservation i j) x ≠ 0)

def LinearCheck (E : Equations) (r : Row9) (cert : LinearCertificate) : Prop :=
  cert.1 ≠ 0 ∧ ∀ k : Fin 9, linearCombination E cert.2 k = (cert.1 • r) k

instance (E : Equations) (r : Row9) (cert : LinearCertificate) : Decidable (LinearCheck E r cert) := by
  unfold LinearCheck
  infer_instance

def BranchCheck (c : Cell) (br : Branch) : Prop :=
  match branchCertificate c br with
  | .skip => mixedEmpty c = true ∧ br.val < 8
  | .emptyScalar i cert => mode c br i = 0 ∧ LinearCheck (branchEquations c br) (blockEll i) cert
  | .emptyBlock i cert => mode c br i = 0 ∧ ∀ j : Fin 4,
      LinearCheck (branchEquations c br) (blockObservation i j) (cert j)
  | .separated ts => mixedEmpty c = false ∧ ∀ k : Fin 45,
      quadraticCombination (branchEquations c br) ts k = separator c k

instance (c : Cell) (br : Branch) : Decidable (BranchCheck c br) := by
  unfold BranchCheck
  split <;> infer_instance

def TargetCheck (c : Cell) : Prop :=
  if mixedEmpty c then True else
    (∀ k : Fin 7 × Fin 3, evaluate (separator c) (planeForm k) = 0) ∧
    evaluate (separator c) (targetRaw (separatedTarget c)) ≠ 0

instance (c : Cell) : Decidable (TargetCheck c) := by
  unfold TargetCheck
  split <;> infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The kernel checks every integer branch polynomial identity, with no rank premises. -/
theorem checked_branches : ∀ c : Cell, ∀ br : Branch, BranchCheck c br := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The kernel checks every nonempty cell's raw separating form. -/
theorem checked_targets : ∀ c : Cell, TargetCheck c := by
  decide +kernel

private theorem empty_scalar_impossible (c : Cell) (br : Branch) (x : Input) (i : Fin 3)
    (cert : LinearCertificate) (active : mode c br i = 0)
    (checked : LinearCheck (branchEquations c br) (blockEll i) cert) (hx : Fits c br x) : False := by
  exact (hx.2 i active).1 (zero_of_linear_certificate _ _ _ _ checked.1 (funext checked.2) x hx.1)

private theorem empty_block_impossible (c : Cell) (br : Branch) (x : Input) (i : Fin 3)
    (cert : Fin 4 → LinearCertificate) (active : mode c br i = 0)
    (checked : ∀ j, LinearCheck (branchEquations c br) (blockObservation i j) (cert j))
    (hx : Fits c br x) : False := by
  obtain ⟨j, h⟩ := (hx.2 i active).2
  exact h (zero_of_linear_certificate _ _ _ _ (checked j).1 (funext (checked j).2) x hx.1)

/-- Every mixed branch of the 18 cells marked empty is impossible. -/
theorem no_mixed_point (c : Cell) (hc : mixedEmpty c = true) (br : Branch) (mixed : 8 ≤ br.val)
    (x : Input) : ¬ Fits c br x := by
  intro hx
  have h := checked_branches c br
  cases hb : branchCertificate c br with
  | skip =>
    rw [BranchCheck, hb] at h
    omega
  | emptyScalar i cert =>
    rw [BranchCheck, hb] at h
    exact empty_scalar_impossible c br x i cert h.1 h.2 hx
  | emptyBlock i cert =>
    rw [BranchCheck, hb] at h
    exact empty_block_impossible c br x i cert h.1 h.2 hx
  | separated ts =>
    rw [BranchCheck, hb] at h
    simp [hc] at h

/-- In each other cell every actual point's raw square is killed by the recorded form. -/
theorem square_zero_in_cell (c : Cell) (hc : mixedEmpty c = false) (br : Branch)
    (x : Input) (hx : Fits c br x) : evaluate (separator c) (squareCoords x) = 0 := by
  have h := checked_branches c br
  cases hb : branchCertificate c br with
  | skip =>
    rw [BranchCheck, hb] at h
    simp [hc] at h
  | emptyScalar i cert =>
    rw [BranchCheck, hb] at h
    exact (empty_scalar_impossible c br x i cert h.1 h.2 hx).elim
  | emptyBlock i cert =>
    rw [BranchCheck, hb] at h
    exact (empty_block_impossible c br x i cert h.1 h.2 hx).elim
  | separated ts =>
    rw [BranchCheck, hb] at h
    exact zero_of_quadratic_certificate _ _ _ (funext h.2) x hx.1

/-- The 30 cells with potential mixed points cannot cover the six raw target slices. -/
theorem no_cover_in_cell (c : Cell) (hc : mixedEmpty c = false) {m : ℕ} (x : Fin m → Input)
    (fits : ∀ i, ∃ br, Fits c br (x i)) :
    ¬ ∀ j, targetRaw j ∈ planeSpan ⊔ Submodule.span ℚ (Set.range fun i ↦ squareCoords (x i)) := by
  have h := checked_targets c
  simp only [TargetCheck, hc, Bool.false_eq_true, if_false] at h
  intro cover
  refine no_cover_of_raw_separator _ _ h.1 h.2 x ?_ (cover (separatedTarget c))
  intro i
  obtain ⟨br, hbr⟩ := fits i
  exact square_zero_in_cell c hc br (x i) hbr

end Rank22.SplitTwoActiveCertificates

#print axioms Rank22.SplitTwoActiveCertificates.checked_branches
#print axioms Rank22.SplitTwoActiveCertificates.checked_targets
#print axioms Rank22.SplitTwoActiveCertificates.no_mixed_point
#print axioms Rank22.SplitTwoActiveCertificates.no_cover_in_cell
