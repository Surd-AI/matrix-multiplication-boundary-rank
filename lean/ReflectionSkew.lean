import TwoPole

/-! Eight rational reflected product pairs for the three antisymmetric outputs.
Surd AI. The weights are doubled for integer kernel evaluation. -/
namespace Rank22.ReflectionSkew

structure Wedge where
  u : Fin 9 → ℤ
  v : Fin 9 → ℤ
  twiceWeight : Fin 3 → ℤ

def bank : List Wedge := [
  ⟨![-1,1,0,1,0,-1,0,0,0], ![1,0,1,1,1,0,0,0,0], ![0,0,2]⟩,
  ⟨![1,0,1,0,0,0,0,0,0], ![2,0,0,-1,0,1,0,0,0], ![0,-1,-1]⟩,
  ⟨![1,0,1,2,0,0,0,0,0], ![0,0,0,-1,0,1,0,0,0], ![0,1,-1]⟩,
  ⟨![-1,1,0,0,0,0,0,0,0], ![2,0,0,1,1,0,0,0,0], ![-1,0,-1]⟩,
  ⟨![-1,1,0,2,0,0,0,0,0], ![0,0,0,1,1,0,0,0,0], ![1,0,-1]⟩,
  ⟨![0,0,0,0,0,0,1,0,0], ![0,0,0,0,0,0,0,1,0], ![2,0,0]⟩,
  ⟨![0,0,0,0,0,0,1,0,0], ![0,0,0,0,0,0,0,0,1], ![0,2,0]⟩,
  ⟨![0,0,0,0,0,0,0,1,0], ![0,0,0,0,0,0,0,0,1], ![0,0,2]⟩]

def target (i j : Fin 9) (k : Fin 3) : ℤ :=
  let p : ℕ := if k=2 then 1 else 0
  let q : ℕ := if k=0 then 1 else 2
  if i.val/3 ≠ j.val/3 then 0
  else if i.val%3=p ∧ j.val%3=q then 1
  else if i.val%3=q ∧ j.val%3=p then -1
  else 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem eight_wedge_formula : bank.length = 8 ∧ ∀ (i j : Fin 9) (k : Fin 3),
    (bank.map (fun e => e.twiceWeight k * (e.u i * e.v j - e.v i * e.u j))).sum =
      2 * target i j k := by decide

#print axioms eight_wedge_formula
end Rank22.ReflectionSkew
