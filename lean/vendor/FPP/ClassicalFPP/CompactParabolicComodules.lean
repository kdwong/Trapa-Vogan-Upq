import ClassicalFPP.CompactParabolicCochains
import ClassicalFPP.RationalComoduleProduct
import ClassicalFPP.RationalComoduleExact

noncomputable section

open ClassicalFPP.RationalComodule TauCeti.Comodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
private abbrev compactAmbientCoaction : TauCeti.Comodule ℂ B P.k :=
  (Q.compactLieAtLeviGroup hC).adjoint
local notation "K" => compactAmbientCoaction Q hC

private abbrev compactIntersectionSubcomodule (A : LieSubalgebra ℂ 𝔤)
    (dA : TauCeti.Comodule ℂ B A)
    (hA : (A.incl.toLinearMap.rTensor B).comp dA.coact =
      Q.ambientPair.adjoint.coact.comp A.incl.toLinearMap) :
    letI := (Q.compactLieAtLeviGroup hC).adjoint
    TauCeti.Subcomodule ℂ B P.k :=
  subcomoduleOfAlgebraicPoints hB (K) (A.comap P.k.incl).toSubmodule (by
    intro p x hx
    let y : A := ⟨(x : 𝔤), hx⟩
    have hK := atPoint_natural p P.k.incl.toLinearMap (Q.compactLieAtLeviGroup_adjoint hC) x
    have hA' := atPoint_natural p A.incl.toLinearMap hA y
    change atPoint p Q.ambientPair.adjoint (x : 𝔤) = (atPoint p (K) x : 𝔤) at hK
    change atPoint p Q.ambientPair.adjoint (x : 𝔤) = (atPoint p dA y : 𝔤) at hA'
    change (atPoint p (K) x : 𝔤) ∈ A
    rw [hK.symm.trans hA']
    exact (atPoint p dA y).property)

/-- The rational compact Levi coaction on the compact intersection of a stable subalgebra. -/
abbrev compactIntersectionComodule (A : LieSubalgebra ℂ 𝔤)
    (dA : TauCeti.Comodule ℂ B A)
    (hA : (A.incl.toLinearMap.rTensor B).comp dA.coact =
      Q.ambientPair.adjoint.coact.comp A.incl.toLinearMap) :
    TauCeti.Comodule ℂ B (A.comap P.k.incl) := by
  let _ := (K)
  exact (compactIntersectionSubcomodule Q hC hB A dA hA).instComodule

theorem compactIntersectionComodule_inclusion (A : LieSubalgebra ℂ 𝔤)
    (dA : TauCeti.Comodule ℂ B A)
    (hA : (A.incl.toLinearMap.rTensor B).comp dA.coact =
      Q.ambientPair.adjoint.coact.comp A.incl.toLinearMap) :
    ((A.comap P.k.incl).incl.toLinearMap.rTensor B).comp
        (Q.compactIntersectionComodule hC hB A dA hA).coact =
      (K).coact.comp (A.comap P.k.incl).incl.toLinearMap := by
  let _ := (K)
  let _ := Q.compactIntersectionComodule hC hB A dA hA
  exact (compactIntersectionSubcomodule Q hC hB A dA hA).subtype.map_coact

/-- The rational compact Levi coaction on the compact parabolic quotient. -/
abbrev compactParabolicQuotientComodule :
    TauCeti.Comodule ℂ B (P.k ⧸ (Q.q.comap P.k.incl).toSubmodule) :=
  letI := (K)
  RationalComodule.quotient
    (compactIntersectionSubcomodule Q hC hB Q.q Q.parabolicPair.adjoint Q.parabolic_adjoint)

theorem compactParabolicQuotientComodule_projection :
    ((Q.q.comap P.k.incl).toSubmodule.mkQ.rTensor B).comp (K).coact =
      (Q.compactParabolicQuotientComodule hC hB).coact.comp
        (Q.q.comap P.k.incl).toSubmodule.mkQ := by
  let _ := (K)
  let _ := RationalComodule.quotient
    (compactIntersectionSubcomodule Q hC hB Q.q Q.parabolicPair.adjoint Q.parabolic_adjoint)
  exact (RationalComodule.quotientMap
    (compactIntersectionSubcomodule Q hC hB Q.q Q.parabolicPair.adjoint Q.parabolic_adjoint)).map_coact

private def compactRadicalSwap :
    (P.k.comap Q.u.incl) ≃ₗ[ℂ] (Q.u.comap P.k.incl) where
  toFun x := ⟨⟨x.val.val, x.property⟩, x.val.property⟩
  invFun x := ⟨⟨x.val.val, x.property⟩, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Inclusion of the compact positive nilradical into the compact Lie algebra. -/
abbrev compactRadicalCompactIncl : P.k.comap Q.u.incl →ₗ⁅ℂ⁆ P.k :=
  (Q.q.comap P.k.incl).incl.comp Q.compactRadicalInParabolic

/-- The rational compact Levi coaction on the compact positive nilradical. -/
abbrev compactRadicalComodule : TauCeti.Comodule ℂ B (P.k.comap Q.u.incl) :=
  transport (Q.compactIntersectionComodule hC hB Q.u Q.radicalCoaction Q.radical_adjoint)
    (compactRadicalSwap Q)

theorem compactRadicalComodule_inclusion :
    (Q.compactRadicalCompactIncl.toLinearMap.rTensor B).comp
        (Q.compactRadicalComodule hC hB).coact =
      (K).coact.comp Q.compactRadicalCompactIncl.toLinearMap := by
  let _ := (K)
  let _ := Q.compactIntersectionComodule hC hB Q.u Q.radicalCoaction Q.radical_adjoint
  let _ := Q.compactRadicalComodule hC hB
  let S := compactIntersectionSubcomodule Q hC hB Q.u Q.radicalCoaction Q.radical_adjoint
  exact (S.subtype.comp (transportHom
    (Q.compactIntersectionComodule hC hB Q.u Q.radicalCoaction Q.radical_adjoint)
    (compactRadicalSwap Q))).map_coact

end ClassicalFPP.ProperThetaStableParabolic
