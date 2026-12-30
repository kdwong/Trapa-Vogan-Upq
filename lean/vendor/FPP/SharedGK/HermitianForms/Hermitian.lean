import SharedGK.Modules.Basic
import SharedGK.LowestTypes.AlgebraicActions
import SharedGK.RationalRepresentations.Points
import ClassicalFPP.ComplexPointHom
import ClassicalFPP.ExternalHermitianCriterion
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianHarishChandraModules

/-! Invariant Hermitian forms on joint representations and their coordinate presentations. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open LieAlgebra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GKCoordinates.Presentation

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} (R : P.Presentation)

/-- The prescribed complex group is the group of points of the chosen coordinates. -/
def pointsEquiv : R.K ≃* WithConv (A →ₐ[ℂ] ℂ) :=
  MulEquiv.ofBijective ((pointPullback R.coord.toBialgHom).comp (ABPTV.points R.pair.group)) (by
    constructor
    · intro k l h
      have he : R.point k = R.point l := congrArg WithConv.ofConv h
      apply R.pair.group.point.injective
      apply AlgHom.ext
      intro y
      obtain ⟨x, rfl⟩ := R.coord.surjective y
      exact DFunLike.congr_fun he x
    · intro p
      obtain ⟨k, e⟩ := R.point_surjective p.ofConv
      exact ⟨k, WithConv.ext e⟩)

end GKCoordinates.Presentation

universe u

variable {A₀ g₀ : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] {P : CartanPair A₀ g₀}

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "C" => WithConv (A₀ →ₐ[ℝ] ℝ)

namespace ABPTV

variable (R : P.pairCoordinates.Presentation)

/-- The compact real points in the specified complex algebraic group. -/
def realInclusion : C →* R.K :=
  R.pointsEquiv.symm.toMonoidHom.comp (RationalComodule.complexPointHom A₀)

theorem point_realInclusion (k : C) :
    R.point (realInclusion R k) = complexPoint A₀ k.ofConv :=
  congrArg WithConv.ofConv (R.pointsEquiv.apply_symm_apply
    (RationalComodule.complexPointHom A₀ k))

end ABPTV

end ClassicalFPP
