import ClassicalFPP.CartanCompactLiePairs
import ClassicalFPP.ParabolicCompactDegree

noncomputable section

open Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "J" => Q.oppositeParabolic.comap P.k.incl
local notation "M" => Q.compactLieAtLeviGroup hC
local notation "i" => compactIntersectionIncl (P := P) Q.oppositeParabolic

private theorem opposite_inclusion_eq :
    Q.oppositeParabolic.incl.comp Q.oppositePair.inclusion = Q.ambientPair.inclusion := by
  apply LieHom.ext
  intro D
  exact DFunLike.congr_fun Q.levi_inclusion D

private def compactOppositeAdjointSubcomodule :
    letI := (M).adjoint
    TauCeti.Subcomodule ℂ B P.k :=
  subcomoduleOfAlgebraicPoints hB (M).adjoint (J).toSubmodule (by
    intro p x hx
    change P.k.incl (atPoint p (M).adjoint x) ∈ Q.oppositeParabolic
    let y : Q.oppositeParabolic := ⟨P.k.incl x, hx⟩
    have hK := atPoint_natural p P.k.incl.toLinearMap (Q.compactLieAtLeviGroup_adjoint hC) x
    have hQ := atPoint_natural p Q.oppositeParabolic.incl.toLinearMap Q.oppositePair_adjoint y
    change atPoint p Q.ambientPair.adjoint (P.k.incl x) = P.k.incl (atPoint p (M).adjoint x) at hK
    change atPoint p Q.ambientPair.adjoint (P.k.incl x) = (atPoint p Q.oppositePair.adjoint y : 𝔤) at hQ
    rw [← hK, hQ]
    exact (atPoint p Q.oppositePair.adjoint y).property)

set_option backward.isDefEq.respectTransparency false in
/-- The intersection of the opposite parabolic with the compact Lie algebra,
with the adjoint coaction and the tangent inclusion of the compact Levi group. -/
def compactOppositeParabolicPair : GKCoordinates B J where
  inclusion :=
    { toFun := fun D ↦ ⟨(M).inclusion D, by
        change P.k.incl ((M).inclusion D) ∈ Q.oppositeParabolic
        have h := DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) D
        change P.k.incl ((M).inclusion D) = Q.ambientPair.inclusion D at h
        have hO : (Q.oppositePair.inclusion D : 𝔤) = Q.ambientPair.inclusion D :=
          DFunLike.congr_fun Q.opposite_inclusion_eq D
        rw [h, ← hO]
        exact (Q.oppositePair.inclusion D).property⟩
      map_add' := fun x y ↦ Subtype.ext ((M).inclusion.map_add x y)
      map_smul' := fun c x ↦ Subtype.ext ((M).inclusion.map_smul c x)
      map_lie' := fun {x y} ↦ Subtype.ext ((M).inclusion.map_lie x y) }
  adjoint :=
    letI := (M).adjoint
    TauCeti.Subcomodule.instComodule (Q.compactOppositeAdjointSubcomodule hC hB)

local notation "O" => Q.compactOppositeParabolicPair hC hB

theorem compactOppositeParabolicPair_inclusion :
    (J).incl.comp (O).inclusion = (M).inclusion := by
  apply LieHom.ext
  intro D
  rfl

theorem compactOppositeParabolicPair_adjoint :
    ((J).incl.toLinearMap.rTensor B).comp (O).adjoint.coact =
      (M).adjoint.coact.comp (J).incl.toLinearMap :=
  letI := (M).adjoint
  (TauCeti.Subcomodule.subtype (Q.compactOppositeAdjointSubcomodule hC hB)).map_coact

theorem compactOppositeParabolicPair_intoOpposite_inclusion :
    (i).comp (O).inclusion = Q.oppositePair.inclusion := by
  apply LieHom.ext
  intro D
  apply Subtype.ext
  exact (DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) D).trans
    (DFunLike.congr_fun Q.opposite_inclusion_eq D).symm

set_option backward.isDefEq.respectTransparency false in
theorem compactOppositeParabolicPair_intoOpposite_adjoint :
    ((i).toLinearMap.rTensor B).comp (O).adjoint.coact =
      Q.oppositePair.adjoint.coact.comp (i).toLinearMap := by
  let p := Q.oppositeParabolic.incl.toLinearMap
  let k := P.k.incl.toLinearMap
  let j := (J).incl.toLinearMap
  apply LinearMap.ext
  intro x
  have hp : Function.Injective (p.rTensor B) :=
    Module.Flat.rTensor_preserves_injective_linearMap p Subtype.val_injective
  apply hp
  change p.rTensor B ((i).toLinearMap.rTensor B ((O).adjoint.coact x)) =
    p.rTensor B (Q.oppositePair.adjoint.coact (i x))
  have hcomp : p.comp (i).toLinearMap = k.comp j := LinearMap.ext fun _ ↦ rfl
  rw [← LinearMap.rTensor_comp_apply, hcomp, LinearMap.rTensor_comp_apply]
  have h₁ := LinearMap.congr_fun (Q.compactOppositeParabolicPair_adjoint hC hB) x
  have h₂ := LinearMap.congr_fun (Q.compactLieAtLeviGroup_adjoint hC) (j x)
  have h₃ := LinearMap.congr_fun Q.oppositePair_adjoint (i x)
  exact (congrArg (k.rTensor B) h₁).trans (h₂.trans h₃.symm)

instance compactOppositePresentation [R : (M).Presentation] : (O).Presentation :=
  R.subalgebra _ (Q.compactOppositeParabolicPair_inclusion hC hB)
    (Q.compactOppositeParabolicPair_adjoint hC hB)

end ClassicalFPP.ProperThetaStableParabolic
