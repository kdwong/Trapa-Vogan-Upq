import ClassicalFPP.HeckeDifferentialDefect
import ClassicalFPP.PairHeckeLocalUnits
import ClassicalFPP.CompactDualRegular

noncomputable section

open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct DirectSum RingTheory.LinearMap

namespace ClassicalFPP.PairHecke

variable {C ι g : Type*} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (P : GKCoordinates C g) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ℛ" => (CompactHecke.algebra D : Type _)
local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)
local notation "T" => U ⊗[ℂ] ℛ
local notation "Tfull" => U ⊗[ℂ] C⋆
local notation "CU" => EnvelopingCoaction.comodule P.adjoint hP
local notation "CR" => CompactHecke.compactRegularCoaction D hD hfin
local notation "ρ" => EnvelopingCoaction.algebraMap P.adjoint hP
local notation "c" => coefficientMap D hD hfin
local notation "weakProduct" => HeckeOperators.tensorOperator (C := C) (R := ℛ) ρ c

/-- The weak Hecke tensor space with the adjoint and left regular compact coactions. -/
@[implicit_reducible] def weakTensorCoaction : TauCeti.Comodule ℂ C T :=
  letI := CU
  letI := CR
  tensor ℂ C U ℛ

local notation "CT" => weakTensorCoaction D hD hfin P hP

/-- The inclusion of compact tensors into tensors over the full convolution dual. -/
def weakTensorInFull : T →ₗ[ℂ] Tfull :=
  (CompactHecke.algebra D).toSubmodule.subtype.lTensor U

omit [DecidableEq ι] in
theorem weakTensorInFull_injective : Function.Injective (weakTensorInFull (g := g) D) := by
  let i := (CompactHecke.algebra D).toSubmodule.subtype
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (CompactHecke.algebra D).toSubmodule.ker_subtype
  have he : (r.lTensor U).comp (weakTensorInFull (g := g) D) = LinearMap.id := by
    apply TensorProduct.ext'
    intro u f
    exact congrArg (fun v : ℛ ↦ u ⊗ₜ[ℂ] v) (LinearMap.congr_fun hr f)
  exact Function.LeftInverse.injective (fun x ↦ LinearMap.congr_fun he x)

local notation "e" => weakTensorInFull (g := g) D

/-- The inclusion respects the ordered multiplication. -/
theorem weakTensorInFull_mul (x y : T) :
    e (weakProduct x y) = FullHecke.product ρ (e x) (e y) := by
  have h (u v : U) (f k : ℛ) :
      e (weakProduct (u ⊗ₜ[ℂ] f) (v ⊗ₜ[ℂ] k)) =
        FullHecke.product ρ (e (u ⊗ₜ[ℂ] f)) (e (v ⊗ₜ[ℂ] k)) := by
    classical
    obtain ⟨s, hs⟩ := TensorProduct.exists_finset (ρ v)
    rw [HeckeOperators.tensorOperator_tmul_apply (C := C) (R := ℛ) ρ c u v f k s hs, map_sum]
    change _ = HeckeOperators.tensorOperator (C := C) (R := C⋆) ρ FullHecke.coefficient
      (u ⊗ₜ[ℂ] (f : C⋆)) (v ⊗ₜ[ℂ] (k : C⋆))
    rw [HeckeOperators.tensorOperator_tmul_apply (C := C) (R := C⋆) ρ FullHecke.coefficient
      u v (f : C⋆) (k : C⋆) s hs]
    rfl
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul u f =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul v k => exact h u v f k

set_option maxHeartbeats 970000 in
/-- Left multiplication by a point in the full realization is the point
action on weak Hecke tensors. -/
theorem weakTensorInFull_atPoint (p : C →ₐ[ℂ] ℂ) (z : T) :
    e (atPoint p (CT) z) =
      FullHecke.product ρ ((1 : U) ⊗ₜ[ℂ] toConv p.toLinearMap) (e z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u f =>
    change e (atPoint p (CT) (u ⊗ₜ[ℂ] f)) =
      FullHecke.product ρ ((1 : U) ⊗ₜ[ℂ] toConv p.toLinearMap) (u ⊗ₜ[ℂ] (f : C⋆))
    let cU : TauCeti.Comodule ℂ C U := CU
    let cR : TauCeti.Comodule ℂ C ℛ := CR
    have h₁ : atPoint p (CT) (u ⊗ₜ[ℂ] f) = atPoint p cU u ⊗ₜ[ℂ] atPoint p cR f :=
      @RationalComodule.atPoint_tensor C U ℛ inferInstance inferInstance
        inferInstance inferInstance inferInstance inferInstance p cU cR u f
    have h₂ : ((atPoint p cR f : ℛ) : C⋆) = toConv p.toLinearMap * (f : C⋆) :=
      CompactHecke.compactRegular_atPoint D hD hfin p f
    have h₃ : FullHecke.product ρ ((1 : U) ⊗ₜ[ℂ] toConv p.toLinearMap) (u ⊗ₜ[ℂ] (f : C⋆)) =
        atPoint p cU u ⊗ₜ[ℂ] (toConv p.toLinearMap * (f : C⋆)) :=
      FullHecke.product_left_point_tmul P hP p u (f : C⋆)
    exact (congrArg e h₁).trans
      ((congrArg (fun t : C⋆ ↦ atPoint p cU u ⊗ₜ[ℂ] t) h₂).trans h₃.symm)

set_option maxHeartbeats 970000 in
/-- Compact convolution on the left is contraction of the weak tensor coaction. -/
theorem weakTensor_leftConvolution (f : ℛ) (z : T) :
    weakProduct ((1 : U) ⊗ₜ[ℂ] f) z =
      LinearMap.tensorComponent (f : C⋆).ofConv ((CT).coact z) := by
  have ho : HeckeOperators.leftEnveloping (R := ℛ) (1 : U) = LinearMap.id :=
    TensorProduct.ext' (fun u k ↦ by rw [HeckeOperators.leftEnveloping_tmul, one_mul, LinearMap.id_apply])
  rw [HeckeOperators.tensorOperator_tmul, Module.End.mul_apply, ho, LinearMap.id_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul u k =>
    rw [HeckeOperators.leftConvolution_tmul]
    change TensorProduct.map LinearMap.id (((LinearMap.mul ℂ ℛ).flip k).comp (c f)) (ρ u) =
      LinearMap.tensorComponent (f : C⋆).ofConv (tensorCombine (ρ u ⊗ₜ[ℂ] (CR).coact k))
    generalize ρ u = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | tmul v a =>
      have he : LinearMap.tensorComponent ((c f a : ℛ) : C⋆).ofConv ((CR).coact k) = c f a * k :=
        @CompactHecke.rationalCoaction_component C ι ℛ
          inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
          D hD hfin (NonUnitalAlgHom.lmul ℂ ℛ) (CompactHecke.compactRegular_localUnit D hD) (c f a) k
      rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
        LinearMap.flip_apply, LinearMap.mul_apply', ← he]
      generalize (CR).coact k = w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul y b =>
        simp only [tensorCombine_tmul_tmul, LinearMap.tensorComponent_tmul, TensorProduct.tmul_smul]
        rfl

end ClassicalFPP.PairHecke
