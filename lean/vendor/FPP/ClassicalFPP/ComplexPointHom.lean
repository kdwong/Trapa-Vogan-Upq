import Mathlib.RingTheory.HopfAlgebra.GroupLike
import ClassicalFPP.ComplexPointFamily

noncomputable section

open WithConv
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

variable (A₀ : Type*) [CommRing A₀] [HopfAlgebra ℝ A₀]

/-- The canonical homomorphism from real points to points of the complexified Hopf algebra. -/
def complexPointHom : WithConv (A₀ →ₐ[ℝ] ℝ) →*
    WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ) where
  toFun p := toConv (complexPoint A₀ p.ofConv)
  map_one' := by
    apply WithConv.ext
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.ext
    intro a
    change complexPoint A₀ (1 : WithConv (A₀ →ₐ[ℝ] ℝ)).ofConv (1 ⊗ₜ[ℝ] a) =
      (1 : WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ)) (1 ⊗ₜ[ℝ] a)
    simp [AlgHom.convOne_apply, TensorProduct.counit_tmul, Algebra.smul_def]
  map_mul' p q := by
    apply WithConv.ext
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.ext
    intro a
    change complexPoint A₀ (p * q).ofConv (1 ⊗ₜ[ℝ] a) =
      (toConv (complexPoint A₀ p.ofConv) * toConv (complexPoint A₀ q.ofConv)) (1 ⊗ₜ[ℝ] a)
    rw [complexPoint_tmul, one_mul, AlgHom.convMul_apply, AlgHom.convMul_apply,
      TensorProduct.comul_tmul]
    change (Algebra.TensorProduct.lift p.ofConv q.ofConv (fun _ _ ↦ Commute.all ..)
        (Coalgebra.comul (R := ℝ) a) : ℂ) =
      Algebra.TensorProduct.lift (complexPoint A₀ p.ofConv) (complexPoint A₀ q.ofConv)
        (fun _ _ ↦ Commute.all ..)
        (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm ℝ ℂ ℝ ℂ ℂ ℂ A₀ A₀
          (((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) ⊗ₜ[ℝ] Coalgebra.comul (R := ℝ) a))
    generalize Coalgebra.comul (R := ℝ) a = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, Complex.ofReal_add, hx, hy]
    | tmul b c =>
      simp [TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
        Algebra.TensorProduct.lift_tmul, complexPoint_tmul]

@[simp] theorem complexPointHom_apply (p : WithConv (A₀ →ₐ[ℝ] ℝ)) :
    (complexPointHom A₀ p).ofConv = complexPoint A₀ p.ofConv := rfl

/-- Evaluation of an algebraic character at the complex points of its group. -/
def evaluateGroupLike {C₀ : Type*} [CommRing C₀] [HopfAlgebra ℂ C₀]
    (c : GroupLike ℂ C₀) : WithConv (C₀ →ₐ[ℂ] ℂ) →* ℂˣ where
  toFun p := Units.map p.ofConv.toMonoidHom (GroupLike.toUnits ℂ c)
  map_one' := by
    apply Units.ext
    exact c.isGroupLikeElem_val.counit_eq_one
  map_mul' p q := by
    apply Units.ext
    change (p * q).ofConv (c : C₀) = p.ofConv (c : C₀) * q.ofConv (c : C₀)
    rw [AlgHom.convMul_apply, c.isGroupLikeElem_val.comul_eq_tmul_self]
    rfl

end ClassicalFPP.RationalComodule
