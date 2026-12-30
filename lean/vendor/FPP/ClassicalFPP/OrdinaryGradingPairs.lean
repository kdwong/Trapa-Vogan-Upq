import ClassicalFPP.OrdinaryCompactPair
import ClassicalFPP.OrdinaryGradedProjection
import ClassicalFPP.RationalPointSeparation

/-! The ordinary parabolic and Levi with the action of the compact stabilizer. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical
namespace ClassicalFPP.OrdinaryGrading
open RationalComodule TauCeti.Comodule
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] (P : CartanPair A g)
  (u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B)
local notation "G" => ℂ ⊗[ℝ] g
local notation "C" => ℂ ⊗[ℝ] A


variable (H : ℂ ⊗[ℝ] g) (hB : AlgebraicPointsSeparate B)
  (hH : (compactPair P u).adjoint.coact H = H ⊗ₜ[ℂ] (1 : B))
local notation "O" => compactPair P u
local notation "q" => nonnegativeAdjointSubalgebra H
local notation "Z" => OrdinaryInduction.SRV.elementCentralizer H

include hH in
theorem tangent_centralizes (D : AlgebraicGroupLieAlgebra ℂ B) :
    ⁅H,(O).inclusion D⁆ = 0 := by
  have h1 : tangentFunctional B D 1 = 0 := by
    change Coalgebra.counit (R := ℂ) (D.val 1) = 0
    rw [D.val.map_one_eq_zero,map_zero]
  rw [← lie_skew,← compact_differential P u,hH,LinearMap.tensorComponent_tmul,h1,
    zero_smul,neg_zero]

include hH in
theorem point_fixes (p : B →ₐ[ℂ] ℂ) : atPoint p (O).adjoint H = H := by
  change LinearMap.tensorComponent p.toLinearMap ((O).adjoint.coact H) = H
  rw [hH,LinearMap.tensorComponent_tmul,AlgHom.toLinearMap_apply,map_one,one_smul]

include hH in
theorem stable_parabolic (p : B →ₐ[ℂ] ℂ) (X : G) (hx : X ∈ q) :
    atPoint p (O).adjoint X ∈ q := by
  let e := atPointLieEquiv p (O).adjoint (compact_bracket P u)
  have he : e H = H := (atPointLieEquiv_apply _ _ _ _).trans (point_fixes P u H hH p)
  have h := map_mem_nonnegativeAdjoint e H hx
  have he' : e X = atPoint p (O).adjoint X := atPointLieEquiv_apply _ _ _ _
  rw [he,he'] at h
  exact h

include hH in
theorem stable_levi (p : B →ₐ[ℂ] ℂ) (X : G) (hx : X ∈ Z) :
    atPoint p (O).adjoint X ∈ Z := by
  change ⁅H,X⁆ = 0 at hx
  change ⁅H,atPoint p (O).adjoint X⁆ = 0
  have he := atPoint_lie p (O).adjoint (compact_bracket P u) H X
  rw [hx,map_zero,point_fixes P u H hH p] at he
  exact he.symm

/-- Restriction of the adjoint coaction to a stable Lie subalgebra
containing the image of the compact Lie algebra. -/
def stablePair (W : LieSubalgebra ℂ (G))
    (hi : ∀ D, (O).inclusion D ∈ W)
    (hw : ∀ p X, X ∈ W → atPoint p (O).adjoint X ∈ W) : GKCoordinates B W where
  inclusion :=
    { toFun D := ⟨(O).inclusion D,hi D⟩
      map_add' D E := Subtype.ext ((O).inclusion.map_add D E)
      map_smul' z D := Subtype.ext ((O).inclusion.map_smul z D)
      map_lie' {D E} := Subtype.ext ((O).inclusion.map_lie D E) }
  adjoint := letI := (O).adjoint
    (subcomoduleOfAlgebraicPoints hB (O).adjoint W.toSubmodule hw).instComodule

theorem stablePair_adjoint (W : LieSubalgebra ℂ (G))
    (hi : ∀ D, (O).inclusion D ∈ W)
    (hw : ∀ p X, X ∈ W → atPoint p (O).adjoint X ∈ W) :
    W.incl.toLinearMap.rTensor B ∘ₗ (stablePair P u hB W hi hw).adjoint.coact =
      (O).adjoint.coact ∘ₗ W.incl.toLinearMap :=
  letI := (O).adjoint
  (subcomoduleOfAlgebraicPoints hB (O).adjoint W.toSubmodule hw).subtype.map_coact

def parabolicPair : GKCoordinates B (q) :=
  stablePair P u hB (q) (fun D ↦ adjointCentralizer_le_nonnegative H
    (tangent_centralizes P u H hH D)) (stable_parabolic P u H hH)

def leviPair : GKCoordinates B (Z) :=
  stablePair P u hB (Z) (tangent_centralizes P u H hH) (stable_levi P u H hH)

local notation "Q" => parabolicPair P u H hB hH
local notation "M" => leviPair P u H hB hH

theorem parabolic_adjoint :
    (q).incl.toLinearMap.rTensor B ∘ₗ (Q).adjoint.coact =
      (O).adjoint.coact ∘ₗ (q).incl.toLinearMap :=
  stablePair_adjoint P u hB (q) (fun D ↦ adjointCentralizer_le_nonnegative H
    (tangent_centralizes P u H hH D)) (stable_parabolic P u H hH)

theorem levi_adjoint :
    (Z).incl.toLinearMap.rTensor B ∘ₗ (M).adjoint.coact =
      (O).adjoint.coact ∘ₗ (Z).incl.toLinearMap :=
  stablePair_adjoint P u hB (Z) (tangent_centralizes P u H hH) (stable_levi P u H hH)

end ClassicalFPP.OrdinaryGrading
