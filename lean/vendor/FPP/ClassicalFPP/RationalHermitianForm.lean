import ClassicalFPP.PairHermitianDual
import ClassicalFPP.PairCategory

noncomputable section

open scoped ComplexConjugate
open CategoryTheory TauCeti.Comodule WithConv ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (X : Representations.{u} P) (γ : PairConjugation P)
  (hB : AlgebraicPointsSeparate B) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (b : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ)

local notation "D" => restrictedHermitianDual X γ hB hP
local notation "ev" => restrictedHermitianEvaluation X γ hB hP
local notation "Points" => WithConv (B →ₐ[ℂ] ℂ)
local notation "c" => X.coaction

variable
  (hLie : ∀ x u v, b (X.action x u) v = b u (-X.action (γ.lie x) v))
  (hPoints : ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) u v,
    b (atPoint (γ.coordinate.point p).ofConv X.coaction u) (atPoint p.ofConv X.coaction v) = b u v)

include hPoints in
private theorem formMap_point (p : Points) (v u : X.V) :
    hermitianDualMap b (atPoint p.ofConv c v) u =
      hermitianDualMap b v (atPoint (γ.coordinate.point p⁻¹).ofConv c u) := by
  have he := hPoints p (atPoint (γ.coordinate.point p⁻¹).ofConv c u) v
  rw [γ.coordinate.point_inv, ← atPoint_convMul, mul_inv_cancel, atPoint_convOne] at he
  simpa only [hermitianDualMap_apply, γ.coordinate.point_inv] using he

include hPoints in
private def formLift :
    letI := X.coaction
    letI := (D).coaction
    Hom ℂ B X.V (D).V :=
  restrictedHermitianLift X γ hB X.coaction hP (hermitianDualMap b) (formMap_point X γ b hPoints)

include hPoints in
private theorem formLift_evaluate (u v : X.V) :
    letI := X.coaction
    letI := (D).coaction
    ev (formLift X γ hB hP b hPoints v) u = b u v :=
  restrictedHermitianLift_evaluation X γ hB X.coaction hP (hermitianDualMap b)
    (formMap_point X γ b hPoints) v u

include hLie hPoints in
/-- An algebraically invariant sesquilinear form induces a map into the rational Hermitian dual. -/
def formToRestrictedHermitianDual : X ⟶ D := by
  letI := X.coaction
  letI := (D).coaction
  let F := formLift X γ hB hP b hPoints
  refine ofMap F.toLinearMap ⟨?_, ?_⟩
  · intro x v
    apply restrictedHermitianEvaluation_injective X γ hB hP
    apply LinearMap.ext
    intro u
    change ev (F (X.action x v)) u = ev ((D).action x (F v)) u
    calc
      ev (F (X.action x v)) u = b u (X.action x v) := formLift_evaluate X γ hB hP b hPoints _ _
      _ = -b (X.action (γ.lie x) u) v := by
        have h := hLie (γ.lie x) u v
        rw [γ.involutive x, map_neg] at h
        simpa only [neg_neg] using (congrArg Neg.neg h).symm
      _ = -ev (F v) (X.action (γ.lie x) u) :=
        congrArg Neg.neg (formLift_evaluate X γ hB hP b hPoints _ _).symm
      _ = ev ((D).action x (F v)) u := (restrictedHermitianDual_action_apply X γ hB hP x (F v) u).symm
  · exact F.map_coact.symm

@[simp] theorem formToRestrictedHermitianDual_evaluation (u v : X.V) :
    ev (linearMap (formToRestrictedHermitianDual X γ hB hP b hLie hPoints) v) u = b u v :=
  formLift_evaluate X γ hB hP b hPoints u v

theorem formToRestrictedHermitianDual_injective (hb : b.Nondegenerate) :
    Function.Injective (linearMap (formToRestrictedHermitianDual X γ hB hP b hLie hPoints)) := by
  intro v w h
  apply hermitianDualMap_injective b hb
  apply LinearMap.ext
  intro u
  simpa only [formToRestrictedHermitianDual_evaluation, hermitianDualMap_apply] using congrArg (fun z : (D).V ↦ ev z u) h

end ClassicalFPP.Representations
