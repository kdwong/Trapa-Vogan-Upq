import ClassicalFPP.OrdinaryGradingPairs
import SharedGK.Modules.Structure

/-! Ordinary parabolics for reductive Lie algebras, including nontrivial
centres. Only the compact subgroup fixing the grading is needed. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
namespace ClassicalFPP.ReductiveGrading
open RationalComodule TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B]
    [LieRing l] [LieAlgebra ℂ l] [FiniteDimensional ℂ l]
    (O : GKCoordinates B l) (S : O.Presentation)
    (H : l) (hH : O.adjoint.coact H = H ⊗ₜ[ℂ] (1 : B))

local notation "q" => nonnegativeAdjointSubalgebra H
local notation "Z" => OrdinaryInduction.SRV.elementCentralizer H

include S hH in
theorem tangent_centralizes (D : AlgebraicGroupLieAlgebra ℂ B) :
    ⁅H,O.inclusion D⁆ = 0 := by
  have h1 : tangentFunctional B D 1 = 0 := by
    change Coalgebra.counit (R := ℂ) (D.val 1) = 0
    rw [D.val.map_one_eq_zero,map_zero]
  have hd : LinearMap.tensorComponent (tangentFunctional B D) (O.adjoint.coact H) =
      ⁅O.inclusion D,H⁆ := S.adjoint_differential D H
  rw [← lie_skew,← hd,hH,LinearMap.tensorComponent_tmul,h1,
    zero_smul,neg_zero]

include hH in
theorem point_fixes (p : B →ₐ[ℂ] ℂ) : atPoint p O.adjoint H = H := by
  change LinearMap.tensorComponent p.toLinearMap (O.adjoint.coact H) = H
  rw [hH,LinearMap.tensorComponent_tmul,AlgHom.toLinearMap_apply,map_one,one_smul]

include S hH in
theorem stable_parabolic (p : B →ₐ[ℂ] ℂ) (X : l) (hx : X ∈ q) :
    atPoint p O.adjoint X ∈ q := by
  let e := atPointLieEquiv p O.adjoint (S.preservesBracket)
  have he : e H = H := (atPointLieEquiv_apply _ _ _ _).trans (point_fixes O H hH p)
  have h := map_mem_nonnegativeAdjoint e H hx
  have he' : e X = atPoint p O.adjoint X := atPointLieEquiv_apply _ _ _ _
  rw [he,he'] at h
  exact h

include S hH in
theorem stable_levi (p : B →ₐ[ℂ] ℂ) (X : l) (hx : X ∈ Z) :
    atPoint p O.adjoint X ∈ Z := by
  change ⁅H,X⁆ = 0 at hx
  change ⁅H,atPoint p O.adjoint X⁆ = 0
  have he := atPoint_lie p O.adjoint (S.preservesBracket) H X
  rw [hx,map_zero,point_fixes O H hH p] at he
  exact he.symm

/-- Restriction of the adjoint coaction to a stable Lie subalgebra
containing the image of the compact Lie algebra. -/
def stablePair (W : LieSubalgebra ℂ l)
    (hi : ∀ D, O.inclusion D ∈ W)
    (hw : ∀ p X, X ∈ W → atPoint p O.adjoint X ∈ W) : GKCoordinates B W where
  inclusion :=
    { toFun D := ⟨O.inclusion D,hi D⟩
      map_add' D E := Subtype.ext (O.inclusion.map_add D E)
      map_smul' z D := Subtype.ext (O.inclusion.map_smul z D)
      map_lie' {D E} := Subtype.ext (O.inclusion.map_lie D E) }
  adjoint := letI := O.adjoint
    (subcomoduleOfAlgebraicPoints S.separates O.adjoint W.toSubmodule hw).instComodule

theorem stablePair_adjoint (W : LieSubalgebra ℂ l)
    (hi : ∀ D, O.inclusion D ∈ W)
    (hw : ∀ p X, X ∈ W → atPoint p O.adjoint X ∈ W) :
    W.incl.toLinearMap.rTensor B ∘ₗ (stablePair O S W hi hw).adjoint.coact =
      O.adjoint.coact ∘ₗ W.incl.toLinearMap :=
  letI := O.adjoint
  (subcomoduleOfAlgebraicPoints S.separates O.adjoint W.toSubmodule hw).subtype.map_coact

def parabolicPair : GKCoordinates B (q) :=
  stablePair O S (q) (fun D ↦ adjointCentralizer_le_nonnegative H
    (tangent_centralizes O S H hH D)) (stable_parabolic O S H hH)

def leviPair : GKCoordinates B (Z) :=
  stablePair O S (Z) (tangent_centralizes O S H hH) (stable_levi O S H hH)

local notation "Q" => parabolicPair O S H hH
local notation "M" => leviPair O S H hH

theorem parabolic_adjoint :
    (q).incl.toLinearMap.rTensor B ∘ₗ (Q).adjoint.coact =
      O.adjoint.coact ∘ₗ (q).incl.toLinearMap :=
  stablePair_adjoint O S (q) (fun D ↦ adjointCentralizer_le_nonnegative H
    (tangent_centralizes O S H hH D)) (stable_parabolic O S H hH)

theorem levi_adjoint :
    (Z).incl.toLinearMap.rTensor B ∘ₗ (M).adjoint.coact =
      O.adjoint.coact ∘ₗ (Z).incl.toLinearMap :=
  stablePair_adjoint O S (Z) (tangent_centralizes O S H hH) (stable_levi O S H hH)

end ClassicalFPP.ReductiveGrading
