import TwoPole

/-! Eliminating every occurrence of a fixed output direction costs three products. -/

namespace Rank22.RayRepair

variable {F : Type*} [Field F]
abbrev I := Fin 3

private def project (a : Atom F) (w : M3 F) (z t : I) : Atom F :=
  { a with right := fun k i => a.right k i - a.right z t * w k i }

private theorem entry_project (a : Atom F) (w : M3 F) (z t i j l k v u : I) :
    entry (project a w z t) i j l k v u =
      entry a i j l k v u - entry a i j l k z t * w v u := by
  simp only [entry, project]
  ring

private def restore (w : M3 F) (z t s : I) : Atom F :=
  ⟨fun i j => if i = t ∧ j = s then 1 else 0,
   fun l k => if l = s ∧ k = z then 1 else 0, w⟩

private theorem sum_restore (w : M3 F) (z t i j l k v u : I) :
    ∑ s, entry (restore w z t s) i j l k v u = mmEntry F i j l k z t * w v u := by
  by_cases hit : i = t ∧ j = l ∧ k = z
  · obtain ⟨rfl, rfl, rfl⟩ := hit
    simp [entry, restore, mmEntry]
  · have zero (s : I) : entry (restore w z t s) i j l k v u = 0 := by
      by_cases a : i = t ∧ j = s
      · have b : ¬(l = s ∧ k = z) := fun b => hit ⟨a.1, a.2.trans b.1.symm, b.2⟩
        simp [entry, restore, a, b]
      · simp [entry, restore, a]
    simp [zero, mmEntry, show ¬(j = l ∧ k = z ∧ i = t) from fun h => hit ⟨h.2.2, h.1, h.2.1⟩]

/-- With a common output normalized at (z,t), replace its m terms by
three. All other input factors are reused with projected output factors. -/
theorem repair {n m : ℕ} (a : Fin n → Atom F) (b : Fin m → Atom F)
    (w : M3 F) (z t : I) (h : Decomposition (Fin.addCases a b))
    (ray : ∀ s k i, (b s).right k i = (b s).right z t * w k i) :
    ∃ c : Fin (n + 3) → Atom F, Decomposition c := by
  refine ⟨Fin.addCases (fun s => project (a s) w z t) (restore w z t), ?_⟩
  intro i j l k v u
  have projected (v u : I) :
      (∑ s, entry (project (Fin.addCases a b s) w z t) i j l k v u) =
      mmEntry F i j l k v u - mmEntry F i j l k z t * w v u := by
    simp only [entry_project, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [h i j l k v u, h i j l k z t]
  have kill (s : Fin m) : entry (project (b s) w z t) i j l k v u = 0 := by
    simp [project, entry, ray s v u]
  have projected' := projected v u
  rw [Fin.sum_univ_add] at projected' ⊢
  simp only [Fin.addCases_left, Fin.addCases_right, kill, Finset.sum_const_zero,
    add_zero] at projected'
  simp only [Fin.addCases_left, Fin.addCases_right, sum_restore, projected', sub_add_cancel]

/-- Every minimum length decomposition uses at most three terms on an output ray. -/
theorem multiplicity_le_three {n m : ℕ} (a : Fin n → Atom F) (b : Fin m → Atom F)
    (w : M3 F) (z t : I) (h : Decomposition (Fin.addCases a b))
    (ray : ∀ s k i, (b s).right k i = (b s).right z t * w k i)
    (minimal : ∀ {p : ℕ} (c : Fin p → Atom F), Decomposition c → n + m ≤ p) : m ≤ 3 := by
  obtain ⟨c, hc⟩ := repair a b w z t h ray
  exact Nat.le_of_add_le_add_left (minimal c hc)

#print axioms repair
#print axioms multiplicity_le_three

end Rank22.RayRepair
