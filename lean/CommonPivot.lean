import PadicLift
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! Two arbitrary exceptional summands, via a common maximal 2-adic coordinate. -/
namespace Rank22.CommonPivot
open Rank22
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
abbrev C := Fin 3 × Fin 3
def val {K : Type*} [Mul K] (a : Atom K) (i j k : C) : K :=
  a.left i.1 i.2 * a.middle j.1 j.2 * a.right k.1 k.2
def atom {K : Type*} (u v w : C → K) : Atom K :=
  ⟨fun i j => u (i,j), fun i j => v (i,j), fun i j => w (i,j)⟩

private theorem max_coord (p : Atom Q₂) :
    ∃ i j k : C, ∀ x y z : C, ‖val p x y z‖ ≤ ‖val p i j k‖ := by
  classical
  obtain ⟨⟨i,j,k⟩, _, h⟩ := Finset.exists_max_image
    (Finset.univ : Finset (C × C × C))
    (fun t => ‖val p t.1 t.2.1 t.2.2‖) Finset.univ_nonempty
  exact ⟨i,j,k,fun x y z => h (x,y,z) (Finset.mem_univ _)⟩

private def ratio (x s : Q₂) (hs : s ≠ 0) (h : ‖x‖ ≤ ‖s‖) : Z₂ :=
  ⟨x/s, by rw [norm_div]; exact (div_le_iff₀ (norm_pos_iff.mpr hs)).2 (by simpa using h)⟩

private theorem norm_second (p q : Q₂) :
    ‖q‖ ≤ max ‖p+q‖ ‖p‖ := by
  have h := Padic.nonarchimedean (p+q) (-p)
  rwa [show p+q + -p = q by abel, norm_neg] at h

theorem integral_atom (p : Atom Q₂) (h : ∀ i j k, ‖val p i j k‖ ≤ 1) :
    ∃ a : Atom Z₂, ∀ i j k, padicInclusion (val a i j k) = val p i j k := by
  obtain ⟨i,j,k,mx⟩ := max_coord p
  by_cases zero : val p i j k = 0
  · refine ⟨atom (fun _ => 0) (fun _ => 0) (fun _ => 0), ?_⟩
    intro x y z
    have hz := mx x y z
    rw [zero,norm_zero] at hz
    have hv := norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))
    rw [hv]
    simp [atom,val]
  · let u (x : C) : Z₂ := ⟨val p x j k,h x j k⟩
    let v (y : C) := ratio (val p i y k) (val p i j k) zero (mx i y k)
    let w (z : C) := ratio (val p i j z) (val p i j k) zero (mx i j z)
    refine ⟨atom u v w, ?_⟩
    intro x y z
    change val p x j k * (val p i y k / val p i j k) *
        (val p i j z / val p i j k) = val p x y z
    field_simp [zero]
    simp only [val]
    ring

theorem integral_pair (p q : Atom Q₂) (h : ∀ i j k, ‖val p i j k + val q i j k‖ ≤ 1) :
    ∃ a b c : Atom Z₂, ∀ i j k, padicInclusion
      (val a i j k + val b i j k + val c i j k) = val p i j k + val q i j k := by
  classical
  obtain ⟨i,j,k,mx⟩ := max_coord p
  by_cases good : ‖val p i j k‖ ≤ 1
  · have hP x y z := (mx x y z).trans good
    have hQ x y z := (norm_second (val p x y z) (val q x y z)).trans
      (max_le (h x y z) (hP x y z))
    obtain ⟨a,ha⟩ := integral_atom p hP
    obtain ⟨b,hb⟩ := integral_atom q hQ
    refine ⟨a,b,atom (fun _ => 0) (fun _ => 0) (fun _ => 0),?_⟩
    intro x y z
    rw [map_add,map_add,ha,hb]
    simp [val,atom]
  · have gt : 1 < ‖val p i j k‖ := lt_of_not_ge good
    have eqn : ‖val q i j k‖ = ‖val p i j k‖ := by
      by_contra ne
      have lt := h i j k
      rw [Padic.add_eq_max_of_ne (Ne.symm ne)] at lt
      exact good ((le_max_left _ _).trans lt)
    have hp : val p i j k ≠ 0 := by
      intro hz
      rw [hz,norm_zero] at gt
      exact (not_lt_of_ge zero_le_one) gt
    have hq : val q i j k ≠ 0 := by
      intro hz
      rw [← eqn,hz,norm_zero] at gt
      exact (not_lt_of_ge zero_le_one) gt
    have mq (x y z : C) : ‖val q x y z‖ ≤ ‖val q i j k‖ := by
      rw [eqn]
      exact (norm_second _ _).trans (max_le ((h x y z).trans gt.le) (mx x y z))
    let e (x y z : C) : Z₂ := ⟨val p x y z + val q x y z,h x y z⟩
    let v (y : C) := ratio (val p i y k) (val p i j k) hp (mx i y k)
    let w (z : C) := ratio (val p i j z) (val p i j k) hp (mx i j z)
    let u' (x : C) := ratio (val q x j k) (val q i j k) hq (mq x j k)
    let v' (y : C) := ratio (val q i y k) (val q i j k) hq (mq i y k)
    refine ⟨atom (fun x => e x j k) v w,
      atom u' (fun y => e i y k - e i j k * v y) w,
      atom u' v' (fun z => e i j z - e i j k * w z),?_⟩
    intro x y z
    change (val p x j k + val q x j k) * (val p i y k / val p i j k) *
        (val p i j z / val p i j k) +
      (val q x j k / val q i j k) * ((val p i y k + val q i y k) -
        (val p i j k + val q i j k) * (val p i y k / val p i j k)) *
        (val p i j z / val p i j k) +
      (val q x j k / val q i j k) * (val q i y k / val q i j k) *
        ((val p i j z + val q i j z) - (val p i j k + val q i j k) *
        (val p i j z / val p i j k)) = val p x y z + val q x y z
    field_simp [hp,hq]
    simp only [val]
    ring

theorem padic_two_exceptional_ge22 {n : ℕ} (low : TomarRankGe23)
    (ordinary : Fin n → Atom Q₂) (p q : Atom Q₂)
    (ho : ∀ s i j k, ‖val (ordinary s) i j k‖ ≤ 1)
    (exactness : ∀ i j k : C, (∑ s, val (ordinary s) i j k) +
      (val p i j k + val q i j k) = mmEntry Q₂ i.1 i.2 j.1 j.2 k.1 k.2) : 22 ≤ n+2 := by
  classical
  choose g hg using fun s => integral_atom (ordinary s) (ho s)
  let residual (i j k : C) : Z₂ := mmEntry Z₂ i.1 i.2 j.1 j.2 k.1 k.2 -
    ∑ s, val (g s) i j k
  have hr (i j k : C) : padicInclusion (residual i j k) = val p i j k + val q i j k := by
    simp only [residual,map_sub,map_mmEntry,map_sum,hg]
    rw [← exactness i j k]
    abel
  have hi (i j k : C) : ‖val p i j k + val q i j k‖ ≤ 1 := by
    rw [← hr]
    exact (residual i j k).property
  obtain ⟨a,b,c,habc⟩ := integral_pair p q hi
  have main (i j k : C) : (∑ s, val (g s) i j k) +
      (val a i j k + val b i j k + val c i j k) =
      mmEntry Z₂ i.1 i.2 j.1 j.2 k.1 k.2 := by
    have hthree : val a i j k + val b i j k + val c i j k = residual i j k :=
      padicInclusion_injective ((habc i j k).trans (hr i j k).symm)
    rw [hthree]
    dsimp only [residual]
    abel
  let last (s : Fin 3) : Atom Z₂ := if s=0 then a else if s=1 then b else c
  let allTerms : Fin (n+3) → Atom Z₂ := Fin.addCases g last
  have hd : Decomposition allTerms := by
    intro i j l m v w
    change (∑ s, val (allTerms s) (i,j) (l,m) (v,w)) = _
    simp only [allTerms,Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right,Fin.sum_univ_three]
    simpa [last, add_assoc] using main (i,j) (l,m) (v,w)
  have bound := low.length _ (hd.map padicResidue)
  omega

theorem rational_two_exceptional_ge22 {n : ℕ} (low : TomarRankGe23)
    (ordinary : Fin n → Atom ℚ) (p q : Atom ℚ)
    (ho : ∀ s i j k, ‖rationalInclusion (val (ordinary s) i j k)‖ ≤ 1)
    (exactness : ∀ i j k : C, (∑ s, val (ordinary s) i j k) +
      (val p i j k + val q i j k) = mmEntry ℚ i.1 i.2 j.1 j.2 k.1 k.2) : 22 ≤ n+2 := by
  have vm (a : Atom ℚ) (i j k : C) :
      val (atomMap rationalInclusion a) i j k = rationalInclusion (val a i j k) := by
    simp [val,atomMap]
  apply padic_two_exceptional_ge22 low (fun s => atomMap rationalInclusion (ordinary s))
    (atomMap rationalInclusion p) (atomMap rationalInclusion q)
  · simpa only [vm] using ho
  · intro i j k
    simpa only [vm,map_add,map_sum,map_mmEntry] using congrArg rationalInclusion (exactness i j k)

#print axioms integral_pair
#print axioms rational_two_exceptional_ge22
end
end Rank22.CommonPivot
