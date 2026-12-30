import ClassicalFPP.CompactDualRegular
import ClassicalFPP.RegularHomTranslation

noncomputable section

open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct DirectSum RingTheory.LinearMap

namespace ClassicalFPP.CompactHecke

variable {C ι : Type*} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))

local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)
local notation "S" => HopfAlgebra.antipode ℂ (A := C)
local notation "λ₀" => ((localUnit D hD (Singleton.singleton i₀) : algebra D) : C⋆)
local notation "J" => convolutionAntipode
local notation "E" => normalizedDensityEquiv D hD hfin i₀ h₀
local notation "cr" => TauCeti.Comodule.instSelf (R := ℂ) (C := C)
local notation "hr" => compactRegularCoaction D hD hfin

private theorem antipode_involutive : Function.Involutive (S) := fun x ↦
  congrArg (fun f : WithConv (C →ₐ[ℂ] C) ↦ f.ofConv x)
    (inv_inv (toConv (AlgHom.id ℂ C)))

private theorem convolutionAntipode_involutive : Function.Involutive (J : C⋆ → C⋆) := by
  intro f
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  change f (S (S x)) = f x
  exact congrArg f (antipode_involutive x)

include h₀ in
private theorem convolutionAntipode_integral : J λ₀ = λ₀ := by
  have hj : IsLeftIntegral (J λ₀) := by
    intro f
    calc
      f * J λ₀ = J (λ₀ * J f) := by
        rw [convolutionAntipode_mul, convolutionAntipode_involutive]
      _ = J f (1 : C) • J λ₀ := by
        rw [integralAtTrivial_right D hD i₀ h₀]
        rfl
      _ = _ := by rw [convolutionAntipode_apply, HopfAlgebra.antipode_one]
  have h := leftIntegral_eq D hD i₀ h₀ _ hj
  rwa [convolutionAntipode_apply, HopfAlgebra.antipode_one,
    integralAtTrivial_one D hD i₀ h₀, one_smul] at h

private theorem convolutionAntipode_density (a : C) :
    J ((E) a : C⋆) = ((E) (S a) : C⋆) := by
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  change ((E) a : C⋆) (S x) = ((E) (S a) : C⋆) x
  rw [normalizedDensityEquiv_apply, normalizedDensityEquiv_apply]
  have h := congrArg (fun f : C⋆ ↦ f (a * S x)) (convolutionAntipode_integral D hD i₀ h₀)
  change λ₀ (S (a * S x)) = λ₀ (a * S x) at h
  have hs : S (a * S x) = S a * x := by
    change (HopfAlgebra.antipodeAlgHom ℂ C) (a * S x) = _
    rw [map_mul]
    exact congrArg (S a * ·) (antipode_involutive x)
  rw [hs] at h
  exact h.symm

include hD hfin i₀ h₀ in
/-- The Hopf antipode preserves the compact Hecke algebra. -/
theorem convolutionAntipode_mem_compactHecke (f : algebra D) :
    J (f : C⋆) ∈ algebra D := by
  let a := (E).symm f
  have hf : ((E) a : C⋆) = (f : C⋆) := congrArg Subtype.val ((E).apply_symm_apply f)
  rw [← hf, convolutionAntipode_density D hD hfin i₀ h₀]
  exact ((E) (S a)).property

/-- Density after inversion identifies the coordinate coalgebra with the left
regular compact Hecke module. -/
def regularDensityEquiv : C ≃ₗ[ℂ] algebra D :=
  (LinearEquiv.ofBijective (S) (antipode_involutive (C := C)).bijective).trans (E)

@[simp] theorem regularDensityEquiv_apply (a : C) :
    regularDensityEquiv D hD hfin i₀ h₀ a = (E) (S a) := rfl

set_option maxHeartbeats 950000 in
/-- The density identification commutes with evaluation of the left compact action. -/
theorem regularDensityEquiv_atPoint (p : C →ₐ[ℂ] ℂ) (a : C) :
    regularDensityEquiv D hD hfin i₀ h₀ (atPoint p (cr) a) =
      atPoint p (hr) (regularDensityEquiv D hD hfin i₀ h₀ a) := by
  apply Subtype.ext
  rw [compactRegular_atPoint, regularDensityEquiv_apply, regularDensityEquiv_apply,
    ← convolutionAntipode_density D hD hfin i₀ h₀, ← convolutionAntipode_density D hD hfin i₀ h₀]
  let f : C⋆ := toConv p.toLinearMap
  have e := multiplyCoefficient_convolution λ₀ (integralAtTrivial_right D hD i₀ h₀) a (J f)
  have e' : ((E) a : C⋆) * J f = ((E) (atPoint p (cr) a) : C⋆) := by
    have hf : (J f).ofConv.comp (S) = p.toLinearMap := by
      apply LinearMap.ext
      intro x
      exact congrArg p (antipode_involutive x)
    rw [hf] at e
    exact e
  calc
    _ = J (((E) a : C⋆) * J f) := congrArg (J) e'.symm
    _ = _ := by rw [convolutionAntipode_mul, convolutionAntipode_involutive]

set_option maxHeartbeats 950000 in
/-- The density identification commutes with the rational left compact action. -/
theorem regularDensityEquiv_colinear (hC : AlgebraicPointsSeparate C) :
    (regularDensityEquiv D hD hfin i₀ h₀).toLinearMap.rTensor C ∘ₗ (cr).coact =
      (hr).coact ∘ₗ (regularDensityEquiv D hD hfin i₀ h₀).toLinearMap :=
  @colinear_of_algebraicPoints C C (algebra D : Type _) inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance hC (cr) (hr)
    (regularDensityEquiv D hD hfin i₀ h₀).toLinearMap
    (regularDensityEquiv_atPoint D hD hfin i₀ h₀)

/-- On the left regular compact Hecke module, the coaction recovers left multiplication. -/
theorem compactComoduleAction_regular :
    compactComoduleAction (W := (algebra D : Type _)) D (hr) = NonUnitalAlgHom.lmul ℂ (algebra D) := by
  apply NonUnitalAlgHom.ext
  intro f
  apply LinearMap.ext
  intro k
  change LinearMap.tensorComponent (f : C⋆).ofConv ((hr).coact k) = f * k
  exact @rationalCoaction_component C ι (algebra D : Type _)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    D hD hfin (NonUnitalAlgHom.lmul ℂ (algebra D)) (compactRegular_localUnit D hD) f k


set_option maxHeartbeats 1000000 in
/-- Under the density identification, right convolution is contraction
against the first factor of the coordinate comultiplication. -/
theorem regularDensityEquiv_rightConvolution (f : C⋆) (a : C) :
    (regularDensityEquiv D hD hfin i₀ h₀
        (LinearMap.tensorComponent f.ofConv
          (TensorProduct.comm ℂ C C (Coalgebra.comul a))) : C⋆) =
      (regularDensityEquiv D hD hfin i₀ h₀ a : C⋆) * f := by
  have hs : LinearMap.tensorComponent (f.ofConv.comp (S))
      (Coalgebra.comul (R := ℂ) (S a)) =
      S (LinearMap.tensorComponent f.ofConv
        (TensorProduct.comm ℂ C C (Coalgebra.comul a))) := by
    rw [comul_antipode]
    generalize Coalgebra.comul (R := ℂ) a = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul,
        LinearMap.tensorComponent_tmul, LinearMap.comp_apply, map_smul]
      exact congrArg (fun z : C ↦ f.ofConv z • (S) y) (antipode_involutive x)
  have h := multiplyCoefficient_convolution λ₀
    (integralAtTrivial_right D hD i₀ h₀) (S a) f
  change ((E) (S a) : C⋆) * f =
    ((E) (LinearMap.tensorComponent (f.ofConv.comp (S))
      (Coalgebra.comul (R := ℂ) (S a))) : C⋆) at h
  rw [hs] at h
  exact h.symm

/-- Under the density identification, right convolution by a point is
left translation of the coordinate argument. -/
theorem regularDensityEquiv_rightPoint (p : WithConv (C →ₐ[ℂ] ℂ)) (a : C) :
    (regularDensityEquiv D hD hfin i₀ h₀ (leftTranslation p a) : C⋆) =
      (regularDensityEquiv D hD hfin i₀ h₀ a : C⋆) * toConv p.ofConv.toLinearMap :=
  regularDensityEquiv_rightConvolution D hD hfin i₀ h₀ (toConv p.ofConv.toLinearMap) a


end ClassicalFPP.CompactHecke

