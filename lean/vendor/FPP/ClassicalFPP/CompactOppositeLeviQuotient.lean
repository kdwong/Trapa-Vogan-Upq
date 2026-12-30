import ClassicalFPP.CompactBottomLayerHomology
import ClassicalFPP.CompactLeviTangentDimension
import Mathlib.LinearAlgebra.Projection
import ClassicalFPP.CompactRelativeBoundedDegrees

noncomputable section

open CategoryTheory Limits Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "J" => Q.oppositeParabolic.comap P.k.incl
local notation "H" => Q.compactOppositeLeviTangent hC hB
local notation "N" => Q.compactOppositeRadicalSubspace.comap (LieHom.toLinearMap (LieSubalgebra.incl (Q.oppositeParabolic.comap P.k.incl)))

/-- The tangent Levi inside the compact opposite parabolic is its Levi intersection. -/
theorem compactOppositeLeviTangent_toSubmodule :
    (H).toSubmodule = Q.compactLeviSubspace.comap (J).incl.toLinearMap := by
  rw [← Q.compactLeviTangent_toSubmodule hC]
  ext x
  constructor
  · rintro ⟨D, rfl⟩
    exact ⟨D, rfl⟩
  · rintro ⟨D, hD⟩
    exact ⟨D, Subtype.ext hD⟩

/-- The Levi tangent and the opposite compact nilradical are complementary
inside the compact opposite parabolic. -/
theorem isCompl_compactOppositeLevi_radical : IsCompl (H).toSubmodule (N) := by
  have hLN : Disjoint Q.compactLeviSubspace Q.compactOppositeRadicalSubspace :=
    Q.compactLeviRadicalDecomposition.2.disjoint.mono_right le_sup_right
  have hH := Q.compactOppositeLeviTangent_toSubmodule hC hB
  constructor
  · apply disjoint_iff.mpr
    apply le_antisymm ?_ bot_le
    intro x hx
    have hxL : (x : P.k) ∈ Q.compactLeviSubspace := by
      have := hx.1
      rwa [hH] at this
    have hx0 := hLN.le_bot (show (x : P.k) ∈
      Q.compactLeviSubspace ⊓ Q.compactOppositeRadicalSubspace from ⟨hxL, hx.2⟩)
    have hz : (x : P.k) = 0 := by simpa only [Submodule.mem_bot] using hx0
    simpa only [Submodule.mem_bot] using (Subtype.ext hz : x = 0)
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    let x' := compactIntersectionIncl (P := P) Q.oppositeParabolic x
    obtain ⟨a, z, hx⟩ := Q.exists_opposite_split x'
    have ha : (a : 𝔤) ∈ P.k := by
      rw [← Q.oppositeLeviProjection_apply x' a z hx]
      exact Q.oppositeLeviProjection_mem_compact x' (x : P.k).property
    have hz : (z : 𝔤) ∈ P.k := by
      have he : (z : 𝔤) = (x : P.k) - (a : 𝔤) := by
        change (z : 𝔤) = (x' : 𝔤) - (a : 𝔤)
        rw [hx]
        abel
      rw [he]
      exact P.k.sub_mem (x : P.k).property ha
    let y : J := ⟨⟨a, ha⟩, (show Q.l.toSubmodule ≤ Q.oppositeParabolic.toSubmodule from le_sup_left) a.property⟩
    let w : J := ⟨⟨z, hz⟩, (show Q.oppositeRadical.toSubmodule ≤ Q.oppositeParabolic.toSubmodule from le_sup_right) z.property⟩
    have hy : y ∈ (H).toSubmodule := by
      rw [hH]
      exact a.property
    exact Submodule.mem_sup.mpr ⟨y, hy, w, z.property, Subtype.ext (Subtype.ext hx.symm)⟩

/-- The opposite compact nilradical as a subspace of its parabolic agrees
with the intersection of the ambient opposite nilradical and the compact Lie algebra. -/
def compactOppositeRadicalIntersectionEquiv :
    (N) ≃ₗ[ℂ] (Q.oppositeRadical ⊓ P.k : LieSubalgebra ℂ 𝔤) where
  toFun x := ⟨((x : J) : P.k), x.property, ((x : J) : P.k).property⟩
  invFun x := ⟨⟨⟨x, x.property.2⟩,
    (show Q.oppositeRadical.toSubmodule ≤ Q.oppositeParabolic.toSubmodule from le_sup_right) x.property.1⟩,
    x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The relative quotient for the bottom-layer homology is the compact
opposite nilradical as a complex vector space. -/
def compactOppositeLeviQuotientEquiv :
    ((J) ⧸ (H).toSubmodule) ≃ₗ[ℂ] (Q.oppositeRadical ⊓ P.k : LieSubalgebra ℂ 𝔤) :=
  (Submodule.quotientEquivOfIsCompl (H).toSubmodule (N)
    (Q.isCompl_compactOppositeLevi_radical hC hB)).trans
      (Q.compactOppositeRadicalIntersectionEquiv)

/-- The relative dimension of the actual compact opposite parabolic is
the degree used in cohomological induction. -/
theorem finrank_compactOppositeLeviQuotient :
    Module.finrank ℂ ((J) ⧸ (H).toSubmodule) = Q.degree :=
  (Q.compactOppositeLeviQuotientEquiv hC hB).finrank_eq.trans Q.finrank_compact_oppositeRadical

/-- Relative homology on the actual compact opposite parabolic vanishes
above the cohomological induction degree. -/
theorem compactOppositeRelativeHomology_isZero_above_degree
    (Y : Representations.{u} (Q.compactOppositeParabolicPair hC hB))
    (n : ℕ) (hn : Q.degree < n) :
    IsZero ((LieCochain.compactPairRelativeChainComplex (H)
      (Q.compactOppositeParabolicPair hC hB) (Q.compactOppositeLeviTangentPair hC hB)
      (Q.compactOppositeParabolicPair_preservesBracket hC hB)
      (Q.compactOppositeLeviTangentPair_adjoint hC hB) hB Y).homology n) := by
  have hm : Module.finrank ℂ ((J) ⧸ (H).toSubmodule) < n := by
    rw [Q.finrank_compactOppositeLeviQuotient hC hB]
    exact hn
  exact (HomologicalComplex.ExactAt.of_isZero
    (LieCochain.compactPairRelativeChain_isZero (H)
      (Q.compactOppositeParabolicPair hC hB) (Q.compactOppositeLeviTangentPair hC hB)
      (Q.compactOppositeParabolicPair_preservesBracket hC hB)
      (Q.compactOppositeLeviTangentPair_adjoint hC hB) hB
      (Q.compactOppositeLeviTangentPair_inclusion hC hB)
      (Q.compactOppositeParabolicPair_adjoint_differential hC hB)
      (Q.compactOppositeLeviTangentPair_full hC hB) Y n hm)).isZero_homology

end ClassicalFPP.ProperThetaStableParabolic
