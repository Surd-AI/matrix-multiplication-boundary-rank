import ResiduePoint

/-! Two bounds for the five-pole chain. Surd AI, with proofs by GPT-6.2 Astra. -/
namespace Rank22.FivePoleChain
open Rank22 Rank22.CommonPivot Rank22.ResiduePoint

/-- Entrywise halving of five simple poles after both distinguished points are projected away. -/
theorem chain_residue {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    (f : R →+* S) (two : (2 : R) ≠ 0) (zero : (2 : S) = 0)
    (a b c b' b'' q : R) (d e h : Fin 5 → R)
    (hq : 2*q =
      (2*d 0)*(b+2*e 0)*(c+2*h 0) +
      (2*d 1)*(b+2*e 1)*(c+2*h 1) +
      (2*d 2)*(b'+2*e 2)*(2*h 2) +
      (a+2*d 3)*(b''+2*e 3)*(2*h 3) +
      (a+2*d 4)*(b''+2*e 4)*(2*h 4)) :
    f q = (f (d 0)+f (d 1))*f b*f c + f a*f b''*(f (h 3)+f (h 4)) := by
  have hh : q =
      d 0*(b+2*e 0)*(c+2*h 0) + d 1*(b+2*e 1)*(c+2*h 1) +
      d 2*(b'+2*e 2)*(2*h 2) + (a+2*d 3)*(b''+2*e 3)*h 3 +
      (a+2*d 4)*(b''+2*e 4)*h 4 := by
    apply mul_left_cancel₀ two
    rw [hq]
    ring
  rw [hh]
  simp only [map_add, map_mul, map_ofNat, zero, zero_mul, mul_zero, add_zero]
  ring

abbrev F := ZMod 2
abbrev I := Fin 3
def single (a : C → F) (p : C) (i j k : C) : F :=
  target i j k - a i * target p j k

def doubleCut (a c : C → F) (p : C) (t : I) (v : I → F) (i j k : C) : F :=
  single a p i j k - c k * ∑ h : I, v h * single a p i j (t,h)

def repair (v w : I → F) (c : C → F) (t : I) (s : Fin 2) : Atom F :=
  atom (fun i => if i.2 = s.succ then v i.1 else 0)
    (fun j => if j.2 = t then
      (if j.1 = s.succ then 1 else 0) - (if j.1 = 0 then w s.succ else 0)
      else 0) c

private theorem contraction (v : I → F) (i j : C) (t : I) :
    (∑ h : I, v h * target i j (t,h)) =
      if i.2 = j.1 ∧ j.2 = t then v i.1 else 0 := by
  rw [Finset.sum_eq_single i.1]
  · by_cases g : i.2 = j.1 ∧ j.2 = t <;> simp [target, mmEntry, g] at *
  · intro h _ ne
    simp [target, mmEntry, Ne.symm ne]
  · simp

theorem repair_entries (v w : I → F) (c : C → F) (p t : I)
    (hv : v p = 1) (hw : w 0 = 1) (i j k : C) :
    (∑ s : Fin 2, val (repair v w c t s) i j k) =
    c k * ∑ h : I, v h * single (fun x => v x.1*w x.2) (p,0) i j (t,h) := by
  simp only [single, mul_sub, Finset.sum_sub_distrib]
  have rearr (h : I) : v h * (v i.1*w i.2*target (p,0) j (t,h)) =
      v i.1*w i.2*(v h * target (p,0) j (t,h)) := by ring
  simp only [rearr, ← Finset.mul_sum, contraction, hv, Fin.sum_univ_two, repair, val, atom]
  rcases i with ⟨i,l⟩
  rcases j with ⟨m,n⟩
  by_cases ht : n=t <;> fin_cases l <;> fin_cases m <;> simp [ht, hw] <;> ring

/-- If a is a rank-one point with pivot column 0, v its column direction, and c·v
has a 1 in row t, the indicated two-point quotient has rank at least 19.
The published single-point bound is an explicit input. -/
theorem double_cut_ge19 (low : BinaryPoint21) {n : ℕ}
    (v w : I → F) (c : C → F) (p t : I) (hv : v p = 1) (hw : w 0 = 1)
    (_hc : ∑ h : I, v h*c (t,h) = 1) (terms : Fin n → Atom F)
    (h : ∀ i j k, (∑ l, val (terms l) i j k) =
      doubleCut (fun x => v x.1*w x.2) c (p,0) t v i j k) : 19 ≤ n := by
  have hh := low (n+2) (fun x => v x.1*w x.2) (p,0) (by simp [hv, hw])
    (Fin.addCases terms (repair v w c t)) (by
      intro i j k
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, h, doubleCut,
        repair_entries v w c p t hv hw, sub_add_cancel, single])
  omega

/-- A chain in the displayed two-point normal form plus n ordinary terms needs
at least 22 terms in total. The formal hypotheses specify the five lifted
products entry by entry, before their common denominator 2 is canceled. -/
theorem five_chain_ge22 {R : Type*} [CommRing R] [IsDomain R] (f : R →+* F)
    (two : (2 : R) ≠ 0) (low : BinaryPoint21) {n : ℕ}
    (v w : I → F) (out : C → F) (p t : I) (hv : v p = 1)
    (hw : w 0 = 1) (hc : ∑ h : I, v h*out (t,h) = 1)
    (ordinary : Fin n → Atom F) (a b c b' b'' : C → R)
    (d e h : Fin 5 → C → R) (q : C → C → C → R)
    (hq : ∀ i j k, 2*q i j k =
      (2*d 0 i)*(b j+2*e 0 j)*(c k+2*h 0 k) +
      (2*d 1 i)*(b j+2*e 1 j)*(c k+2*h 1 k) +
      (2*d 2 i)*(b' j+2*e 2 j)*(2*h 2 k) +
      (a i+2*d 3 i)*(b'' j+2*e 3 j)*(2*h 3 k) +
      (a i+2*d 4 i)*(b'' j+2*e 4 j)*(2*h 4 k))
    (exactness : ∀ i j k, (∑ l, val (ordinary l) i j k) + f (q i j k) =
      doubleCut (fun x => v x.1*w x.2) out (p,0) t v i j k) : 22 ≤ n+5 := by
  let first := atom (fun i => f (d 0 i)+f (d 1 i)) (fun j => f (b j)) (fun k => f (c k))
  let last := atom (fun i => f (a i)) (fun j => f (b'' j)) (fun k => f (h 3 k)+f (h 4 k))
  let both : Fin 2 → Atom F := ![first,last]
  have bound := double_cut_ge19 low v w out p t hv hw hc (Fin.addCases ordinary both) (by
    intro i j k
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_two]
    rw [← exactness]
    congr 1
    change (f (d 0 i)+f (d 1 i))*f (b j)*f (c k) +
      f (a i)*f (b'' j)*(f (h 3 k)+f (h 4 k)) = f (q i j k)
    exact (chain_residue f two (by decide) (a i) (b j) (c k) (b' j) (b'' j)
      (q i j k) (fun l => d l i) (fun l => e l j) (fun l => h l k) (hq i j k)).symm)
  omega

#print axioms chain_residue
#print axioms double_cut_ge19
#print axioms five_chain_ge22

/-- A repeated residue whose varying-slot factor lies on the triple's line
leaves only four simple tensors after the corresponding point cut. -/
theorem repeated_residue {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    (f : R →+* S) (two : (2 : R) ≠ 0) (zero : (2 : S) = 0)
    (a b c b' c' q : R) (d e h : Fin 5 → R)
    (hq : 2*q =
      (2*d 0)*(b'+2*e 0)*(c'+2*h 0) + (2*d 1)*(b'+2*e 1)*(c'+2*h 1) +
      (2*d 2)*(b+2*e 2)*(c+2*h 2) +
      (a+2*d 3)*(b+2*e 3)*(c+2*h 3) + (-a+2*d 4)*(b+2*e 4)*(c+2*h 4)) :
    f q = (f (d 0)+f (d 1))*f b'*f c' + (f (d 2)+f (d 3)+f (d 4))*f b*f c +
      f a*(f (e 3)-f (e 4))*f c + f a*f b*(f (h 3)-f (h 4)) := by
  have half : q =
      d 0*(b'+2*e 0)*(c'+2*h 0) + d 1*(b'+2*e 1)*(c'+2*h 1) +
      d 2*(b+2*e 2)*(c+2*h 2) + d 3*(b+2*e 3)*(c+2*h 3) +
      d 4*(b+2*e 4)*(c+2*h 4) +
      a*((e 3-e 4)*c + b*(h 3-h 4) + 2*(e 3*h 3-e 4*h 4)) := by
    apply mul_left_cancel₀ two
    rw [hq]
    ring
  rw [half]
  simp only [map_add, map_sub, map_mul, map_ofNat, zero, zero_mul, add_zero]
  ring

#print axioms repeated_residue
end Rank22.FivePoleChain
