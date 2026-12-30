import ClassicalFPP.CompactHeckeComodule
import ClassicalFPP.CompactHeckeDensity
import ClassicalFPP.RestrictedDualCoefficients
import Mathlib.Algebra.Algebra.Bilinear

noncomputable section

open WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct DirectSum RingTheory.LinearMap

namespace ClassicalFPP.CompactHecke

variable {C : Type*} [CommRing C] [HopfAlgebra ℂ C]

local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)
local notation "S" => HopfAlgebra.antipode ℂ (A := C)
local notation "Points" => WithConv (C →ₐ[ℂ] ℂ)

/-- Pullback of a convolution functional by inversion. -/
def convolutionAntipode (f : C⋆) : C⋆ := toConv (f.ofConv.comp S)

@[simp] theorem convolutionAntipode_apply (f : C⋆) (x : C) :
    convolutionAntipode f x = f (S x) := rfl

theorem convolutionAntipode_mul (f g : C⋆) :
    convolutionAntipode (f * g) = convolutionAntipode g * convolutionAntipode f := by
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  change (f * g) (S x) = (convolutionAntipode g * convolutionAntipode f) x
  rw [LinearMap.convMul_apply, LinearMap.convMul_apply, comul_antipode]
  generalize Coalgebra.comul (R := ℂ) x = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu => simp only [map_add, ht, hu]
  | tmul x y =>
    simp [TensorProduct.comm_tmul, LinearMap.mul'_apply, mul_comm]

theorem convolutionAntipode_point (p : Points) :
    convolutionAntipode (toConv p.ofConv.toLinearMap) = toConv (p⁻¹).ofConv.toLinearMap := rfl

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ C V)

private abbrev act :=
  letI := c
  comoduleAction (C := C) V

/-- The algebraic contragredient action of a convolution functional on the full dual. -/
def fullDualAction (f : C⋆) : Module.End ℂ (Module.Dual ℂ V) :=
  ((act c) (convolutionAntipode f)).dualMap

theorem fullDualAction_apply (f : C⋆) (φ : Module.Dual ℂ V) (v : V) :
    fullDualAction c f φ v =
      φ (LinearMap.tensorComponent (convolutionAntipode f).ofConv (c.coact v)) := rfl

theorem fullDualAction_mul (f g : C⋆) (φ : Module.Dual ℂ V) :
    fullDualAction c (f * g) φ = fullDualAction c f (fullDualAction c g φ) := by
  apply LinearMap.ext
  intro v
  change φ ((act c) (convolutionAntipode (f * g)) v) =
    φ ((act c) (convolutionAntipode g) ((act c) (convolutionAntipode f) v))
  rw [convolutionAntipode_mul, map_mul, Module.End.mul_apply]

theorem fullDualAction_add (f g : C⋆) (φ : Module.Dual ℂ V) :
    fullDualAction c (f + g) φ = fullDualAction c f φ + fullDualAction c g φ := by
  apply LinearMap.ext
  intro v
  have h : convolutionAntipode (f + g) = convolutionAntipode f + convolutionAntipode g := by
    apply WithConv.ext
    apply LinearMap.ext
    intro x
    rfl
  simp only [fullDualAction_apply, h]
  change φ ((act c) (convolutionAntipode f + convolutionAntipode g) v) = _
  simp only [map_add, LinearMap.add_apply]
  rfl

theorem fullDualAction_smul (z : ℂ) (f : C⋆) (φ : Module.Dual ℂ V) :
    fullDualAction c (z • f) φ = z • fullDualAction c f φ := by
  apply LinearMap.ext
  intro v
  have h : convolutionAntipode (z • f) = z • convolutionAntipode f := by
    apply WithConv.ext
    apply LinearMap.ext
    intro x
    rfl
  simp only [fullDualAction_apply, h]
  change φ ((act c) (z • convolutionAntipode f) v) = _
  simp only [map_smul, LinearMap.smul_apply]
  rfl

/-- The full transpose action restricts to the convolution action on rational functionals. -/
theorem restrictedDual_fullDualAction (hC : AlgebraicPointsSeparate C) (f : C⋆)
    (t : RestrictedDual c hC) :
    restrictedDualEvaluation c hC
      (LinearMap.tensorComponent f.ofConv ((restrictedDualCoaction c hC).coact t)) =
      fullDualAction c f (restrictedDualEvaluation c hC t) := by
  apply LinearMap.ext
  intro v
  let := cofree (B := C) (H := Module.Dual ℂ V)
  let S₀ := restrictedDualSubcomodule c hC
  let j := S₀.subtype
  let E := cofreeCounit (B := C) (H := Module.Dual ℂ V)
  have h := LinearMap.congr_fun j.map_coact t
  have he := congrArg (LinearMap.tensorComponent f.ofConv) h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.tensorComponent_map,
    LinearMap.comp_id] at he
  change E (j (LinearMap.tensorComponent f.ofConv ((restrictedDualCoaction c hC).coact t))) v = _
  change j (LinearMap.tensorComponent f.ofConv ((restrictedDualCoaction c hC).coact t)) =
    LinearMap.tensorComponent f.ofConv ((cofree (B := C) (H := Module.Dual ℂ V)).coact (j t)) at he
  rw [he, cofreeCounit_tensorComponent]
  exact restrictedDual_component c hC f.ofConv t v

end ClassicalFPP.CompactHecke

