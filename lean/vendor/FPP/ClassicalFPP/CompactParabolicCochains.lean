import ClassicalFPP.CompactLeviTangentPair
import ClassicalFPP.MixedQuotientLieCochain
import ClassicalFPP.RelativePairCochainFiltration

noncomputable section

open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "L" => Q.q.comap P.k.incl
local notation "N" => P.k.comap Q.u.incl
local notation "MPair" => Q.compactLieAtLeviGroup hC
local notation "HPair" => Q.compactLeviTangentPair hC hB
local notation "H" => Q.compactLeviTangent hC
local notation "hbr" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hadj" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hfull" => Q.compactLeviTangentPair_full hC hB

/-- The inclusion of the compact positive nilradical into the compact parabolic. -/
def compactRadicalInParabolic : N →ₗ⁅ℂ⁆ L where
  toFun x := ⟨⟨x.val.val, x.property⟩, Q.radical_le_parabolic x.val.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := fun {_ _} ↦ rfl

local notation "t" => Q.compactRadicalInParabolic
private abbrev compactRadicalInCompactLie : N →ₗ[ℂ] P.k :=
  ((Q.q.comap P.k.incl).incl.comp Q.compactRadicalInParabolic).toLinearMap

local notation "i" => compactRadicalInCompactLie Q

variable (Y : Representations.{u} (Q.compactLieAtLeviGroup hC))

local notation "C" => relativePairCochains H MPair HPair hbr hadj hB hinc hder Y
local notation "d" => relativePairCochainDifferential H MPair HPair hbr hadj hB hinc hder Y hfull

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a fixed transverse component of the compact relative complex, the
coboundary restricts to the compact nilradical differential. -/
theorem compactRelativeCochain_mixed_differential (s : (P.k ⧸ (L).toSubmodule) →ₗ[ℂ] P.k)
    (hs : ∀ y, (L).toSubmodule.mkQ (s y) = y) (a c : ℕ) (f : C (a + c))
    (hf : f ∈ relativePairCochainFiltration H MPair HPair hbr hadj hB hinc hder Y L (a + c) c) :
    mixedCochainRestriction i s (a + 1) c
      (((d (a + c) f).val).domDomCongr (finCongr (Nat.add_right_comm a 1 c).symm)) =
      differential (mixedQuotientCochainAction (Q.q.comap P.k.incl) Q.compactRadicalInParabolic
        Y.action c).toLinearMap
        (LieAlgebra.ad ℂ N).toLinearMap a (mixedCochainRestriction i s a c f.val) :=
  mixedCochainRestriction_quotient_differential (Q.q.comap P.k.incl) Q.compactRadicalInParabolic
    Y.action s hs a c f.val hf

end ClassicalFPP.ProperThetaStableParabolic
