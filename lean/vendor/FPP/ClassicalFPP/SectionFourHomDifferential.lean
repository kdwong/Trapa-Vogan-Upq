import ClassicalFPP.RationalInvariantHom
import ClassicalFPP.RationalTangent

/-! Differentiation of the rational endomorphism conjugation coaction. -/

noncomputable section
open ClassicalFPP.RationalComodule TauCeti.Comodule WithConv
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private def homEvaluationLinear (V : Type*) [AddCommGroup V] [Module ℂ V] :
    (Module.End ℂ V ⊗[ℂ] V) →ₗ[ℂ] V :=
  TensorProduct.lift (LinearMap.id : Module.End ℂ V →ₗ[ℂ] Module.End ℂ V)

variable {B V : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (c : TauCeti.Comodule ℂ B V) (hB : AlgebraicPointsSeparate B)

def rationalEndomorphismEvaluation :
    letI := c
    letI := homComodule c c hB
    letI := tensor ℂ B (Module.End ℂ V) V
    Hom ℂ B (Module.End ℂ V ⊗[ℂ] V) V := by
  letI := c
  letI := homComodule c c hB
  letI := tensor ℂ B (Module.End ℂ V) V
  refine ⟨homEvaluationLinear V, ?_⟩
  apply colinear_of_algebraicPoints hB
  intro p z
  let q : WithConv (B →ₐ[ℂ] ℂ) := toConv p
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f v =>
    rw [atPoint_tensor p (homComodule c c hB) c f v]
    change (atPoint q.ofConv (homComodule c c hB) f) (atPoint q.ofConv c v) =
      atPoint q.ofConv c (f v)
    rw [homComodule_atPoint, ← atPoint_convMul, inv_mul_cancel, atPoint_convOne]

theorem rationalEndomorphism_differential
    (D : AlgebraicGroupLieAlgebra ℂ B) (f : Module.End ℂ V) (v : V) :
    letI := c
    letI := homComodule c c hB
    coactComponent (tangentFunctional B D) f v =
      coactComponent (tangentFunctional B D) (f v) -
        f (coactComponent (tangentFunctional B D) v) := by
  letI := c
  letI := homComodule c c hB
  letI := tensor ℂ B (Module.End ℂ V) V
  have h := differential_natural D (rationalEndomorphismEvaluation c hB) (f ⊗ₜ[ℂ] v)
  change coactComponent (tangentFunctional B D) (f v) =
    homEvaluationLinear V (coactComponent (tangentFunctional B D) (f ⊗ₜ[ℂ] v)) at h
  rw [differential_tensor] at h
  change coactComponent (tangentFunctional B D) (f v) =
    (coactComponent (tangentFunctional B D) f) v +
      f (coactComponent (tangentFunctional B D) v) at h
  exact (eq_sub_iff_add_eq).mpr h.symm

end ClassicalFPP.SectionFour
