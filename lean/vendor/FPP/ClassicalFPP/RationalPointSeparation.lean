import ClassicalFPP.RationalPoints
import ClassicalFPP.CompactHeckeComodule
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Jacobson.Ring
import TauCeti.Algebra.Coalgebra.Subcomodule.Basic

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

/-- Complex algebra homomorphisms distinguish elements of the coefficient algebra. -/
def AlgebraicPointsSeparate (B : Type*) [CommRing B] [Algebra ℂ B] : Prop :=
  ∀ a b : B, (∀ p : B →ₐ[ℂ] ℂ, p a = p b) → a = b

/-- A reduced algebra of finite type over \(\mathbb C\) is separated by its complex points. -/
theorem algebraicPointsSeparate_of_reduced_finiteType (B : Type*) [CommRing B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ B] [IsReduced B] : AlgebraicPointsSeparate B := by
  intro a b h
  let _ := isJacobsonRing_of_finiteType (A := ℂ) (B := B)
  have hrad : (⊥ : Ideal B).IsRadical := Ideal.isRadical_bot
  apply sub_eq_zero.mp
  suffices a - b ∈ (⊥ : Ideal B).jacobson by
    rwa [IsJacobsonRing.out (inferInstance : IsJacobsonRing B) hrad, Ideal.mem_bot] at this
  apply Ideal.mem_sInf.mpr
  intro m hm
  let _ : m.IsMaximal := hm.2
  let _ := Ideal.Quotient.field m
  let _ := finite_of_finite_type_of_isJacobsonRing ℂ (B ⧸ m)
  let e : (B ⧸ m) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  apply e.injective
  rw [map_zero]
  let p := e.comp (Ideal.Quotient.mkₐ ℂ m)
  change p (a - b) = 0
  rw [map_sub, h p, sub_self]

variable {B V W : Type*} [CommRing B] [Bialgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Evaluations on the second tensor factor separate tensors if they separate the algebra. -/
theorem tensor_eq_of_algebraicPoints (hB : AlgebraicPointsSeparate B) {x y : V ⊗[ℂ] B}
    (h : ∀ p : B →ₐ[ℂ] ℂ,
      LinearMap.tensorComponent p.toLinearMap x = LinearMap.tensorComponent p.toLinearMap y) :
    x = y := by
  let c := TensorProduct.comm ℂ V B
  apply c.injective
  apply CompactHecke.tensor_eq_of_components
  intro f
  apply hB
  intro p
  have hp (t : V ⊗[ℂ] B) :
      p (LinearMap.tensorComponent f (c t)) = f (LinearMap.tensorComponent p.toLinearMap t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t s ht hs => simp only [map_add, ht, hs]
    | tmul v a =>
      simp only [c, TensorProduct.comm_tmul, LinearMap.tensorComponent_tmul, map_smul,
        smul_eq_mul, AlgHom.toLinearMap_apply, mul_comm]
  rw [hp, hp, h p]

/-- A linear map commuting with all evaluated actions is colinear. -/
theorem colinear_of_algebraicPoints (hB : AlgebraicPointsSeparate B)
    {c : TauCeti.Comodule ℂ B V} {d : TauCeti.Comodule ℂ B W} (f : V →ₗ[ℂ] W)
    (hf : ∀ (p : B →ₐ[ℂ] ℂ) (v : V), f (atPoint p c v) = atPoint p d (f v)) :
    f.rTensor B ∘ₗ c.coact = d.coact ∘ₗ f := by
  apply LinearMap.ext
  intro v
  apply tensor_eq_of_algebraicPoints hB
  intro p
  change LinearMap.tensorComponent p.toLinearMap
      (TensorProduct.map f LinearMap.id (c.coact v)) = _
  rw [LinearMap.tensorComponent_map, LinearMap.comp_id]
  exact hf p v

/-- A subspace stable under all evaluated actions is a rational subcomodule. -/
def subcomoduleOfAlgebraicPoints (hB : AlgebraicPointsSeparate B)
    (c : TauCeti.Comodule ℂ B V) (S : Submodule ℂ V)
    (hS : ∀ (p : B →ₐ[ℂ] ℂ) (v : V), v ∈ S → atPoint p c v ∈ S) :
    let _ := c
    TauCeti.Subcomodule ℂ B V := by
  letI := c
  refine TauCeti.Subcomodule.ofSubmodule S ?_
  intro v hv
  have hExact : Function.Exact S.subtype S.mkQ := by
    rw [LinearMap.exact_iff, Submodule.range_subtype, Submodule.ker_mkQ]
  apply (Module.Flat.rTensor_exact B hExact (c.coact v)).mp
  apply tensor_eq_of_algebraicPoints hB
  intro p
  change LinearMap.tensorComponent p.toLinearMap
      (TensorProduct.map S.mkQ LinearMap.id (c.coact v)) =
    LinearMap.tensorComponent p.toLinearMap 0
  rw [LinearMap.tensorComponent_map, LinearMap.comp_id, map_zero]
  exact Submodule.Quotient.mk_eq_zero S |>.mpr (hS p v hv)

end ClassicalFPP.RationalComodule
