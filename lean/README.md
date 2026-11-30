# Formal algebra used in the rank-22 investigation

These 44 project modules record constraints on possible rank-22 decompositions of 3-by-3 matrix multiplication. Examples include reduction of integral terms modulo two, restrictions on exceptional terms, and polynomial identities for a projected square map. Each theorem carries its field and hypotheses in its Lean declaration. In particular, a theorem which takes a finite-field rank bound as an argument is conditional on that argument.

Build from this directory with Lean 4.30.0 and the pinned mathlib revision:

~~~sh
lake update
lake exe cache get
lake build BaseSquare
lake build
~~~

The first target suffices for the [base-locus implication](BaseSquare.lean). The full build selects every module below. The historical compiler reports include the printed axioms for individual theorems. The final column links a report containing the exact SHA-256 digest of the archived source when one was located. For a source with no matching digest, inspect its statements and rebuild it locally. [Upstream finite-field theorem used by the specialization route](https://github.com/tejasvi/rank333-f2-kernel/tree/0c7c6173c3dc91cf63972f1fe8980b726dd6a8e6)

| Source | Project imports | Matching archived compiler report |
|---|---|---|
| [BaseSquare](BaseSquare.lean) | SplitSquareData | [Report](base-square-verification.txt) |
| [BinaryCube](BinaryCube.lean) | Direct mathlib imports | Source supplied |
| [BlockPair](BlockPair.lean) | PairQuotient | [Report](block-pair-verification.txt) |
| [BlockPairMatrix](BlockPairMatrix.lean) | BlockPair | [Report](block-pair-verification.txt) |
| [CommonPivot](CommonPivot.lean) | PadicLift | [Report](common-pivot-verification.txt) |
| [ComplementaryRowKernel](ComplementaryRowKernel.lean) | Direct mathlib imports | [Report](complementary-row-kernel-verification.txt) |
| [CrossRankExcess](CrossRankExcess.lean) | Direct mathlib imports | Source supplied |
| [DistributedElimination](DistributedElimination.lean) | Direct mathlib imports | [Report](distributed-elimination-verification.txt) |
| [FivePoleChain](FivePoleChain.lean) | ResiduePoint | [Report](five-pole-chain-verification.txt) |
| [FourSlice](FourSlice.lean) | RectangularCutAtoms | [Report](four-slice-verification.txt) |
| [FourSlicePatterns](FourSlicePatterns.lean) | FourSlice | [Report](four-slice-verification.txt) |
| [NormalizedCommutator](NormalizedCommutator.lean) | Direct mathlib imports | [Report](normalized-commutator-verification.txt) |
| [OutputFlag](OutputFlag.lean) | TwoPole | [Report](output-flag-verification.txt) |
| [PadicLift](PadicLift.lean) | TwoPole | [Report](core-verification.txt) |
| [PairQuotient](PairQuotient.lean) | TwoPole | [Report](pair-quotient-verification.txt) |
| [PairSlabIncidence](PairSlabIncidence.lean) | RectangularCut | [Report](pair-slab-incidence-verification.txt) |
| [RayRepair](RayRepair.lean) | TwoPole | [Report](ray-repair-verification.txt) |
| [RectangularCut](RectangularCut.lean) | PairQuotient | [Report](rectangular-cut-verification.txt) |
| [RectangularCutAtoms](RectangularCutAtoms.lean) | RectangularCut, BlockPairMatrix, SimpleSliceSupport | [Report](rectangular-cut-verification.txt) |
| [ReflectionCross](ReflectionCross.lean) | Direct mathlib imports | [Report](reflection-cross-verification.txt) |
| [ReflectionSkew](ReflectionSkew.lean) | TwoPole | [Report](reflection-skew-verification.txt) |
| [ResidentPairs](ResidentPairs.lean) | RectangularCutAtoms | [Report](four-slice-verification.txt) |
| [ResiduePoint](ResiduePoint.lean) | CommonPivot | [Report](square-zero-point-verification.txt) |
| [SevenCore](SevenCore.lean) | TwoPole | [Report](seven-core-verification.txt) |
| [SimpleSliceSupport](SimpleSliceSupport.lean) | Direct mathlib imports | [Report](rectangular-cut-verification.txt) |
| [SlabSaturation](SlabSaturation.lean) | PairSlabIncidence, RectangularCutAtoms, ComplementaryRowKernel | [Report](slab-saturation-verification.txt) |
| [SmirnovPair](SmirnovPair.lean) | PairQuotient | [Report](smirnov-pair-verification.txt) |
| [SplitInnerSkew](SplitInnerSkew.lean) | ReflectionSkew | [Report](split-inner-skew-verification.txt) |
| [SplitInnerSkewLower](SplitInnerSkewLower.lean) | SplitInnerSkew | [Report](split-inner-skew-verification.txt) |
| [SplitSquareCubic](SplitSquareCubic.lean) | SplitSquareNoRayData | [Report](split-square-cubic-verification.txt) |
| [SplitSquareData](SplitSquareData.lean) | Direct mathlib imports | [Report](base-square-verification.txt) |
| [SplitSquareEight](SplitSquareEight.lean) | SplitSquareLength | [Report](split-square-eight-verification.txt) |
| [SplitSquareLength](SplitSquareLength.lean) | SplitSquareProjection, SplitSquareNoRay | [Report](split-square-eight-verification.txt) |
| [SplitSquareNoRay](SplitSquareNoRay.lean) | BaseSquare, SplitSquareQuartic, SplitSquareCubic | [Report](split-square-integrated-verification.txt) |
| [SplitSquareNoRayData](SplitSquareNoRayData.lean) | SplitSquareData | [Report](split-square-cubic-verification.txt) |
| [SplitSquareProjection](SplitSquareProjection.lean) | SplitSquareData, SplitSquareNoRayData | [Report](split-square-integrated-verification.txt) |
| [SplitSquareQuartic](SplitSquareQuartic.lean) | SplitSquareNoRayData | [Report](split-square-integrated-verification.txt) |
| [SplitTwoActiveCertificateData](SplitTwoActiveCertificateData.lean) | SplitTwoActiveCertificates | [Report](split-two-active-verification.txt) |
| [SplitTwoActiveCertificates](SplitTwoActiveCertificates.lean) | SplitSquareProjection | [Report](split-two-active-verification.txt) |
| [SplitTwoActiveElimination](SplitTwoActiveElimination.lean) | SplitTwoActiveCertificateData | [Report](split-two-active-verification.txt) |
| [SquareQuotientLine](SquareQuotientLine.lean) | Direct mathlib imports | [Report](split-square-integrated-verification.txt) |
| [SquareZeroPoint](SquareZeroPoint.lean) | ResiduePoint | [Report](square-zero-point-verification.txt) |
| [SymmetricTwoKoszul](SymmetricTwoKoszul.lean) | SplitInnerSkewLower | [Report](symmetric-two-koszul-verification.txt) |
| [TwoPole](TwoPole.lean) | Direct mathlib imports | [Report](core-verification.txt) |
