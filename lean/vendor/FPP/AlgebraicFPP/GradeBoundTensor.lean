import AlgebraicFPP.GradeBound

/-! Bounds on sums of compact grades. -/
noncomputable section
open Langlands.RealCoveringGroups TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E V : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]

namespace GradeBound

theorem tensor {A : Module.End ℂ E} {B : Module.End ℂ V} {r s : ℝ}
    (ha : GradeBound A r) (hb : GradeBound B s) (T : Module.End ℂ (E ⊗[ℂ] V))
    (hT : ∀ x y, T (x ⊗ₜ[ℂ] y) = A x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] B y) :
    GradeBound T (r+s) := by
  intro S hS w
  induction w using TensorProduct.induction_on with
  | zero => exact S.zero_mem
  | add _ _ hi hj => exact S.add_mem hi hj
  | tmul x y =>
    apply ha (S.comap ((TensorProduct.mk ℂ E V).flip y)) _ x
    intro a h₁ u hu
    apply hb (S.comap (TensorProduct.mk ℂ E V u)) _ y
    intro b h₂ v hv
    refine hS (a+b) (by rw [Complex.add_re]; exact add_le_add h₁ h₂) (u ⊗ₜ[ℂ] v) ?_
    rw [hT,hu,hv]
    simp only [TensorProduct.smul_tmul',TensorProduct.tmul_smul,add_smul]

theorem compact_tensor {D : Type} [CommRing D] [HopfAlgebra ℂ D]
    [TauCeti.Comodule ℂ D E] [TauCeti.Comodule ℂ D V] {x : AlgebraicGroupLieAlgebra ℂ D}
    {r s : ℝ}
    (hu : GradeBound (RationalComodule.lieAction (B := D) E x) r)
    (hv : GradeBound (RationalComodule.lieAction (B := D) V x) s) :
    letI := TauCeti.Comodule.tensor ℂ D E V
    GradeBound (RationalComodule.lieAction (B := D) (E ⊗[ℂ] V) x) (r+s) := by
  letI := TauCeti.Comodule.tensor ℂ D E V
  apply hu.tensor hv
  intro u v
  change coactComponent (tangentFunctional D x) (u ⊗ₜ[ℂ] v) = _
  rw [differential_tensor x]
  rfl

end GradeBound

end ClassicalFPP
