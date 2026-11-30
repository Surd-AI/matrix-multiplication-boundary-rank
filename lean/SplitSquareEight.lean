import SplitSquareLength

/-!
# Exact minimum for the fixed-plane symmetric span model

Surd AI. GPT-6.2 Astra formalized the raw eight-square witness.
The witness constants come from `split-square-eight-relaxed.json`.
-/

namespace Rank22.SplitSquareEight

open Rank22.SplitSquareData Rank22.SplitSquareProjection

/-- The eight singleton directions, in split input coordinates. -/
def vectors : Fin 8 → Input :=
  ![![2, 3, 0, 1, 3, 0, -2, 2, -1],
    ![2, 1, 2, 1, 0, 3, -2, 3, -2],
    ![3, 2, 0, 3, 1, 0, 1, -1, -1],
    ![5, -2, 2, 0, 1, 3, 0, 1, -2],
    ![3, -1, 3, 3, 0, 1, 1, -3, 1],
    ![4, -4, 0, 1, -1, 0, -2, 2, 0],
    ![0, 6, -6, 0, 9, -9, 0, 4, -4],
    ![2, 0, 2, 3, 0, 3, -6, 0, -6]]

/-- Nonzero coefficients of the 21 fixed-plane generators, by target. -/
def planeTerms : Fin 6 → List ((Fin 7 × Fin 3) × ℚ) :=
  ![[((0, 0), (9 / 7)), ((0, 1), (3 / 7)), ((0, 2), (1 / 7)), ((2, 0), (-1 / 4)), ((2, 1), (-1 / 2)), ((2, 2), -1), ((3, 0), (4 / 7)), ((3, 1), (-6 / 7)), ((3, 2), (9 / 7)), ((4, 0), -1), ((4, 1), (-1 / 2)), ((4, 2), (1 / 3)), ((5, 0), (1 / 3)), ((5, 1), (-1 / 2)), ((5, 2), (3 / 4)), ((6, 1), -1), ((6, 2), (1 / 2))],
    [((0, 0), (-6 / 7)), ((0, 1), (5 / 7)), ((0, 2), (4 / 7)), ((2, 0), (1 / 2)), ((2, 2), -2), ((3, 0), (8 / 7)), ((3, 1), (-12 / 7)), ((3, 2), (18 / 7)), ((4, 0), 2), ((4, 2), (2 / 3)), ((5, 0), (2 / 3)), ((5, 1), -1), ((5, 2), (3 / 2)), ((6, 0), (-8 / 7)), ((6, 1), (-5 / 7)), ((6, 2), (3 / 7))],
    [((1, 0), (-6 / 7)), ((1, 1), (5 / 7)), ((1, 2), (4 / 7)), ((2, 0), (1 / 2)), ((2, 2), -2), ((4, 0), 2), ((4, 1), 1), ((4, 2), (-2 / 3)), ((5, 0), (2 / 3)), ((5, 2), (-3 / 2)), ((6, 0), (10 / 7)), ((6, 1), (1 / 7)), ((6, 2), (5 / 7))],
    [((0, 0), (1 / 7)), ((0, 1), (-2 / 7)), ((0, 2), (4 / 7)), ((2, 0), (-1 / 4)), ((2, 1), (1 / 2)), ((2, 2), -1), ((3, 0), (4 / 7)), ((3, 1), (-6 / 7)), ((3, 2), (9 / 7)), ((4, 0), -1), ((4, 1), (1 / 2)), ((4, 2), (1 / 3)), ((5, 0), (1 / 3)), ((5, 1), (-1 / 2)), ((5, 2), (3 / 4)), ((6, 0), (8 / 7)), ((6, 1), (-2 / 7)), ((6, 2), (1 / 14))],
    [((0, 0), (2 / 7)), ((0, 1), (-4 / 7)), ((0, 2), (8 / 7)), ((2, 0), (-1 / 2)), ((2, 1), 1), ((2, 2), -2), ((3, 0), (-12 / 7)), ((3, 1), (11 / 7)), ((3, 2), (-6 / 7)), ((4, 0), -2), ((4, 2), (-2 / 3)), ((5, 0), (2 / 3)), ((5, 2), (-3 / 2)), ((6, 0), (8 / 7)), ((6, 1), (5 / 7)), ((6, 2), (-3 / 7))],
    [((0, 0), (-5 / 7)), ((0, 1), (3 / 7)), ((0, 2), (8 / 7)), ((1, 0), (6 / 7)), ((1, 1), (-5 / 7)), ((1, 2), (-4 / 7)), ((2, 0), (-1 / 4)), ((2, 1), (1 / 2)), ((2, 2), -1), ((3, 0), (-3 / 7)), ((3, 1), (8 / 7)), ((3, 2), (-5 / 7)), ((4, 0), -1), ((4, 1), (-1 / 2)), ((4, 2), (1 / 3)), ((5, 0), (1 / 3)), ((5, 1), (1 / 2)), ((5, 2), (3 / 4)), ((6, 0), (-10 / 7)), ((6, 1), (6 / 7)), ((6, 2), (-17 / 14))]]

/-- Nonzero coefficients of the eight singleton squares, by target. -/
def squareTerms : Fin 6 → List (Fin 8 × ℚ) :=
  ![[(0, (1 / 14)), (1, (-1 / 14)), (2, (-1 / 7)), (3, (-1 / 14)), (5, (1 / 28)), (6, (-1 / 84)), (7, (1 / 42))],
    [(0, (1 / 7)), (1, (-1 / 7)), (3, (-1 / 7)), (5, (-1 / 14)), (6, (-1 / 42)), (7, (1 / 21))],
    [(0, (-1 / 7)), (1, (1 / 7)), (3, (-1 / 7)), (5, (-1 / 14)), (6, (1 / 42)), (7, (1 / 21))],
    [(0, (-1 / 14)), (1, (-1 / 14)), (3, (-1 / 14)), (5, (1 / 28)), (6, (-1 / 84)), (7, (1 / 42))],
    [(0, (-1 / 7)), (1, (-1 / 7)), (3, (1 / 7)), (5, (1 / 14)), (6, (1 / 42)), (7, (1 / 21))],
    [(0, (1 / 14)), (1, (-3 / 14)), (2, (1 / 7)), (3, (3 / 14)), (4, (-1 / 7)), (5, (1 / 28)), (6, (-1 / 84)), (7, (1 / 42))]]

private def planeContribution (j : Fin 6) : Forms :=
  ((planeTerms j).map fun (p, c) ↦ c • planeForm p).sum

private def squareContribution (j : Fin 6) : Forms :=
  ((squareTerms j).map fun (i, c) ↦ c • squareCoords (vectors i)).sum

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The kernel checks all 270 raw symmetric target coefficients. -/
theorem coefficient_check : ∀ (j : Fin 6) (k : Fin 45),
    (planeContribution j + squareContribution j) k = targetRaw j k := by
  decide +kernel

private theorem planeContribution_mem (j : Fin 6) : planeContribution j ∈ planeSpan := by
  unfold planeContribution
  apply list_sum_mem
  intro y hy
  obtain ⟨⟨p, c⟩, _, rfl⟩ := List.mem_map.mp hy
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

private theorem squareContribution_mem (j : Fin 6) :
    squareContribution j ∈ Submodule.span ℚ (Set.range fun i ↦ squareCoords (vectors i)) := by
  unfold squareContribution
  apply list_sum_mem
  intro y hy
  obtain ⟨⟨i, c⟩, _, rfl⟩ := List.mem_map.mp hy
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- These eight squares cover each raw target together with the fixed plane span. -/
theorem eight_covers (j : Fin 6) : targetRaw j ∈ planeSpan ⊔
    Submodule.span ℚ (Set.range fun i ↦ squareCoords (vectors i)) := by
  exact Submodule.mem_sup.mpr ⟨planeContribution j, planeContribution_mem j,
    squareContribution j, squareContribution_mem j, funext (coefficient_check j)⟩

/-- The least number of singleton squares in the fixed-plane symmetric span model is eight. -/
theorem exact_minimum :
    IsLeast {m : ℕ | ∃ x : Fin m → Input, ∀ j : Fin 6, targetRaw j ∈ planeSpan ⊔
      Submodule.span ℚ (Set.range fun i ↦ squareCoords (x i))} 8 := by
  refine ⟨⟨vectors, eight_covers⟩, ?_⟩
  intro m hm
  rcases hm with ⟨x, covers⟩
  exact Rank22.SplitSquareLength.length_ge_eight_of_plane_span x covers

end Rank22.SplitSquareEight

#print axioms Rank22.SplitSquareEight.coefficient_check
#print axioms Rank22.SplitSquareEight.eight_covers
#print axioms Rank22.SplitSquareEight.exact_minimum
