import ClassicalFPP.ExteriorLieAction
import ClassicalFPP.ExteriorTangent
import ClassicalFPP.RationalInducedPair
import ClassicalFPP.RationalPointSeparation
import ClassicalFPP.RationalComoduleExact

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule ClassicalFPP.RationalComodule

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) (Q : GKCoordinates B H)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)

local notation "Wq" => g ⧸ H.toSubmodule
local notation "q" => H.toSubmodule.mkQ

include hi in
theorem atPoint_subpair_adjoint (p : B →ₐ[ℂ] ℂ) (x : H) :
    (atPoint p Q.adjoint x : g) = atPoint p P.adjoint (x : g) :=
  (atPoint_natural p H.incl.toLinearMap hi x).symm

include hi in
theorem atPoint_subpair_stable (p : B →ₐ[ℂ] ℂ) (x : g) (hx : x ∈ H.toSubmodule) :
    atPoint p P.adjoint x ∈ H.toSubmodule := by
  let y : H := ⟨x, hx⟩
  change atPoint p P.adjoint (y : g) ∈ H.toSubmodule
  rw [← atPoint_subpair_adjoint H P Q hi p y]
  exact (atPoint p Q.adjoint y).property

/-- The compact coaction on the bigger Lie algebra descends to its quotient by the invariant subalgebra. -/
abbrev quotientAdjointComodule : TauCeti.Comodule ℂ B Wq :=
  letI := P.adjoint
  RationalComodule.quotient (subcomoduleOfAlgebraicPoints hB P.adjoint H.toSubmodule
    (atPoint_subpair_stable H P Q hi))

local notation "Cq" => quotientAdjointComodule H P Q hi hB

private def quotientAdjointProjection :
    letI := P.adjoint; letI := Cq
    Hom ℂ B g Wq :=
  letI := P.adjoint
  RationalComodule.quotientMap (subcomoduleOfAlgebraicPoints hB P.adjoint H.toSubmodule
    (atPoint_subpair_stable H P Q hi))

theorem atPoint_quotientAdjoint (p : B →ₐ[ℂ] ℂ) (x : g) :
    atPoint p Cq (q x) = q (atPoint p P.adjoint x) := by
  let _ := P.adjoint
  let _ := Cq
  exact atPoint_natural p q (quotientAdjointProjection H P Q hi hB).map_coact x

variable [FiniteDimensional ℂ g]

include hP in
private theorem atPoint_quotientAdjointAction (p : B →ₐ[ℂ] ℂ) (x : H) (v : Wq) :
    atPoint p Cq (quotientAdjointLieHom H x v) =
      quotientAdjointLieHom H (atPoint p Q.adjoint x) (atPoint p Cq v) := by
  obtain ⟨y, rfl⟩ := H.toSubmodule.mkQ_surjective v
  change atPoint p Cq (q ⁅(x : g), y⁆) =
    quotientAdjointLieHom H (atPoint p Q.adjoint x) (atPoint p Cq (q y))
  rw [atPoint_quotientAdjoint, atPoint_quotientAdjoint]
  change q (atPoint p P.adjoint ⁅(x : g), y⁆) =
    q ⁅(atPoint p Q.adjoint x : g), atPoint p P.adjoint y⁆
  rw [atPoint_subpair_adjoint H P Q hi]
  exact congrArg q (by
    simpa only [atPointLieEquiv_apply] using (atPointLieEquiv p P.adjoint hP).map_lie (x : g) y)

variable (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)

omit [FiniteDimensional ℂ g] in
include hinc hder in
private theorem quotientAdjoint_differential (D : AlgebraicGroupLieAlgebra ℂ B) :
    letI := Cq
    quotientAdjointLieHom H (Q.inclusion D) = coactComponent (tangentFunctional B D) := by
  let _ := P.adjoint
  let _ := Cq
  apply LinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := H.toSubmodule.mkQ_surjective v
  have e := RationalComodule.differential_natural D (quotientAdjointProjection H P Q hi hB) x
  change coactComponent (tangentFunctional B D) (q x) =
    q (coactComponent (tangentFunctional B D) x) at e
  change q ⁅(Q.inclusion D : g), x⁆ = coactComponent (tangentFunctional B D) (q x)
  rw [e, hder, show (Q.inclusion D : g) = P.inclusion D from DFunLike.congr_fun hinc D]

variable [Q.Presentation]

/-- The exterior powers of the quotient afford algebraic modules for the smaller pair. -/
def relativeExteriorGKModule (n : ℕ) : Representations Q :=
  Representations.ofCoefficients (ModuleCat.of ℂ (⋀[ℂ]^n Wq)) (relativeExteriorAction H n)
    (exteriorPowerComodule Cq n) <| by
    refine (GKCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩
    · intro D
      change exteriorAction (quotientAdjointLieHom H (Q.inclusion D)) n = _
      rw [quotientAdjoint_differential H P Q hi hB hinc hder]
      exact (differential_exteriorPower Cq D n).symm
    · let _ := Q.adjoint
      let _ := exteriorPowerComodule Cq n
      let _ := tensor ℂ B H (⋀[ℂ]^n Wq)
      let F := TensorProduct.lift (relativeExteriorAction H n).toLinearMap
      refine ⟨⟨F, ?_⟩, rfl⟩
      apply colinear_of_algebraicPoints hB
      intro p t
      have e : F.comp (atPoint p (tensor ℂ B H (⋀[ℂ]^n Wq))) =
          (atPoint p (exteriorPowerComodule Cq n)).comp F := by
        apply TensorProduct.ext'
        intro x w
        simp only [LinearMap.comp_apply, atPoint_tensor p Q.adjoint (exteriorPowerComodule Cq n),
          exteriorPower_atPoint, F, TensorProduct.lift.tmul]
        change exteriorAction (quotientAdjointLieHom H (atPoint p Q.adjoint x)) n
            (exteriorPower.map n (atPoint p Cq) w) =
          exteriorPower.map n (atPoint p Cq) (exteriorAction (quotientAdjointLieHom H x) n w)
        exact (exteriorAction_natural _ _ _
          (atPoint_quotientAdjointAction H P Q hP hi hB p x) n w).symm
      exact LinearMap.congr_fun e t

end ClassicalFPP.LieCochain
