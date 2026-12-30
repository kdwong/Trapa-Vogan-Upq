import ClassicalFPP.CompactContragredient
import ClassicalFPP.RegularLocalCompletion

noncomputable section

open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct DirectSum RingTheory.LinearMap

namespace ClassicalFPP.CompactHecke

universe u

variable {C ι : Type*} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)

local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)
local notation "ℛ" => (algebra D : Type _)
local notation "reg" => NonUnitalAlgHom.lmul ℂ ℛ
local notation "e" => localUnit D hD
local notation "Points" => WithConv (C →ₐ[ℂ] ℂ)

theorem localUnit_mul_of_subset (s t : Finset ι) (hst : s ⊆ t) : e s * e t = e s := by
  apply Subtype.ext
  refine (localUnit_spec D hD t _ ?_).2
  intro i hi x hx
  rw [localUnit_apply D hD s i x hx, if_neg (fun h ↦ hi (hst h))]

theorem compactRegular_localUnit (f : ℛ) : ∃ s, ∀ t, s ⊆ t → (e t) * f = f := by
  obtain ⟨s, hs⟩ := f.property
  refine ⟨s, fun t hst ↦ Subtype.ext ((localUnit_spec D hD t _ ?_).1)⟩
  exact fun i hi x hx ↦ hs i (fun h ↦ hi (hst h)) x hx

theorem compactRegular_rightUnit (f : ℛ) : ∃ s, ∀ t, s ⊆ t → f * e t = f := by
  obtain ⟨s, hs⟩ := f.property
  refine ⟨s, fun t hst ↦ Subtype.ext ((localUnit_spec D hD t _ ?_).2)⟩
  exact fun i hi x hx ↦ hs i (fun h ↦ hi (hst h)) x hx

/-- The left regular compact Hecke module has a rational coaction. -/
abbrev compactRegularCoaction : TauCeti.Comodule ℂ C ℛ :=
  rationalCoaction (V := ℛ) D hD hfin reg (compactRegular_localUnit D hD)

theorem compactRegular_atPoint (p : C →ₐ[ℂ] ℂ) (f : ℛ) :
    ((atPoint p (compactRegularCoaction D hD hfin) f : ℛ) : C⋆) = toConv p.toLinearMap * (f : C⋆) := by
  obtain ⟨s, hs⟩ := compactRegular_localUnit D hD f
  let k : ℛ := ⟨toConv p.toLinearMap * (e s : C⋆),
    (e s).property.elim fun t ht ↦ ⟨t, ht.mul_left D _⟩⟩
  have h := rationalCoaction_component_of_fixed D hD hfin reg (compactRegular_localUnit D hD)
    (toConv p.toLinearMap) k f s (hs s (Finset.Subset.refl s)) rfl
  change atPoint p (compactRegularCoaction D hD hfin) f = k * f at h
  have hf : (e s : C⋆) * (f : C⋆) = (f : C⋆) :=
    congrArg Subtype.val (hs s (Finset.Subset.refl s))
  calc
    _ = (k : C⋆) * (f : C⋆) := congrArg Subtype.val h
    _ = _ := by change (toConv p.toLinearMap * (e s : C⋆)) * (f : C⋆) = _
                rw [mul_assoc, hf]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (c : TauCeti.Comodule ℂ C V) (hC : AlgebraicPointsSeparate C)

local notation "Rdual" => RestrictedDual c hC
local notation "ev" => restrictedDualEvaluation c hC
local notation "creg" => compactRegularCoaction D hD hfin

/-- Restrict the convolution action of a comodule to finitely supported functionals. -/
def compactComoduleAction {W : Type*} [AddCommGroup W] [Module ℂ W]
    (d : TauCeti.Comodule ℂ C W) : ℛ →ₙₐ[ℂ] Module.End ℂ W :=
  letI := d
  (comoduleAction (C := C) W).toNonUnitalAlgHom.comp (NonUnitalSubalgebraClass.subtype (algebra D))

local notation "a" => compactComoduleAction (W := Rdual) D (restrictedDualCoaction c hC)
local notation "RHom" => BalancedTensor.intertwiners (X := ℛ) (Y := Rdual) reg a

private def orbitMap (φ : Module.Dual ℂ V) : ℛ →ₗ[ℂ] Module.Dual ℂ V where
  toFun f := fullDualAction c (f : C⋆) φ
  map_add' f g := fullDualAction_add c (f : C⋆) (g : C⋆) φ
  map_smul' z f := fullDualAction_smul c z (f : C⋆) φ

private theorem orbitMap_atPoint (φ : Module.Dual ℂ V) (p : Points) (f : ℛ) (v : V) :
    orbitMap D c φ (atPoint p.ofConv creg f) v =
      orbitMap D c φ f (atPoint (p⁻¹).ofConv c v) := by
  change fullDualAction c ((atPoint p.ofConv creg f : ℛ) : C⋆) φ v = _
  rw [compactRegular_atPoint, fullDualAction_mul,
    fullDualAction_apply c (toConv p.ofConv.toLinearMap), convolutionAntipode_point]
  rfl


/-- The tensor of matrix coefficients of the action on a full dual vector. -/
private def orbitCoefficients (φ : Module.Dual ℂ V) :
    ℛ →ₗ[ℂ] (Module.Dual ℂ V) ⊗[ℂ] C :=
  ((orbitMap D c φ).rTensor C).comp (creg).coact

private theorem orbitCoefficients_evaluation (φ : Module.Dual ℂ V) (f : ℛ) :
    cofreeCounit (orbitCoefficients D hD hfin c φ f) = orbitMap D c φ f := by
  letI := creg
  change LinearMap.tensorComponent (Coalgebra.counit (R := ℂ))
    ((orbitMap D c φ).rTensor C ((creg).coact f)) = _
  rw [LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id]
  exact congrArg (orbitMap D c φ) (counit_component f)

private theorem orbitCoefficients_mem (φ : Module.Dual ℂ V) (f : ℛ) :
    orbitCoefficients D hD hfin c φ f ∈ restrictedDualSubspace c := by
  apply (mem_restrictedDualSubspace c _).mpr
  intro p v
  change LinearMap.tensorComponent p.ofConv.toLinearMap
    ((orbitMap D c φ).rTensor C ((creg).coact f)) v =
      cofreeCounit (orbitCoefficients D hD hfin c φ f) (atPoint (p⁻¹).ofConv c v)
  rw [LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id,
    orbitCoefficients_evaluation]
  exact orbitMap_atPoint D hD hfin c φ p f v

private def orbitToRestricted (φ : Module.Dual ℂ V) : ℛ →ₗ[ℂ] Rdual :=
  letI := cofree (B := C) (H := Module.Dual ℂ V)
  (orbitCoefficients D hD hfin c φ).codRestrict (restrictedDualSubcomodule c hC).toSubmodule
    (orbitCoefficients_mem D hD hfin c φ)

private theorem orbitToRestricted_evaluation (φ : Module.Dual ℂ V) (f : ℛ) :
    ev (orbitToRestricted D hD hfin c hC φ f) = fullDualAction c (f : C⋆) φ :=
  orbitCoefficients_evaluation D hD hfin c φ f

/-- Acting by compact Hecke functionals on a full dual vector gives a homomorphism
from the regular module into the rational dual. -/
def compactDualOrbit (φ : Module.Dual ℂ V) : RHom := by
  let F := orbitToRestricted D hD hfin c hC φ
  refine ⟨F, fun f g ↦ ?_⟩
  let d := restrictedDualCoaction c hC
  change F (f * g) = LinearMap.tensorComponent (f : C⋆).ofConv (d.coact (F g))
  apply restrictedDualEvaluation_injective c hC
  calc
    _ = fullDualAction c ((f : C⋆) * (g : C⋆)) φ :=
      orbitToRestricted_evaluation D hD hfin c hC φ (f * g)
    _ = fullDualAction c (f : C⋆) (fullDualAction c (g : C⋆) φ) :=
      fullDualAction_mul c (f : C⋆) (g : C⋆) φ
    _ = fullDualAction c (f : C⋆) (ev (F g)) :=
      congrArg (fullDualAction c (f : C⋆)) (orbitToRestricted_evaluation D hD hfin c hC φ g).symm
    _ = _ := (restrictedDual_fullDualAction c hC (f : C⋆) (F g)).symm

@[simp] theorem compactDualOrbit_evaluation (φ : Module.Dual ℂ V) (f : ℛ) :
    ev ((compactDualOrbit D hD hfin c hC φ).val f) = fullDualAction c (f : C⋆) φ :=
  orbitToRestricted_evaluation D hD hfin c hC φ f

end ClassicalFPP.CompactHecke

