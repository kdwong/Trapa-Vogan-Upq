import ClassicalFPP.RationalAdjunction
import ClassicalFPP.HopfCoactionCancellation
import ClassicalFPP.CompactHeckeComodule

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule ClassicalFPP.RationalComodule

namespace ClassicalFPP.RationalAdjunction

attribute [local instance 100] LieRing.ofAssociativeRing

universe a v

variable {A : Type a} {𝔤 𝔥 : Type*} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieRing 𝔥] [LieAlgebra ℂ 𝔥]
  {P : GKCoordinates A 𝔤} [P.Presentation] {Q : GKCoordinates A 𝔥} [Q.Presentation] (Z : Representations.{max a v} Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  {H : Type (max a v)} [AddCommGroup H] [Module ℂ H]
  (σ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ H) (e : H →ₗ[ℂ] Z.V)

local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ
local notation "D" => EnvelopingCoaction.algebraMap P.adjoint hP
local notation "d" => CofreeLieAction.action P.adjoint hP σ
local notation "M" => module Z hP σ e LinearMap.id
local notation "i" => cofreeInclusion Z hP σ e LinearMap.id
local notation "ε" => cofreeCounit (B := A) (H := H)

/-- Evaluation of the cofree tensor at the coalgebra counit. -/
abbrev coefficientMap : (M).V →ₗ[ℂ] H := (ε).comp i

private theorem enveloping_intertwine {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {α : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V} {β : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ W}
    (f : V →ₗ[ℂ] W) (hf : ∀ x y, f (α x y) = β x (f y)) (u : U) (y : V) :
    f (ρ α u y) = ρ β u (f y) := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing y with
  | «ι» x => simpa only [UniversalEnvelopingAlgebra.lift_ι_apply] using hf x y
  | algebraMap c => rw [(ρ α).commutes, (ρ β).commutes]; exact f.map_smul c y
  | add u w hu hw => simp only [map_add, LinearMap.add_apply, hu, hw]
  | mul u w hu hw => simp only [map_mul, Module.End.mul_apply, hu, hw]

theorem coefficientMap_enveloping (u : U) (y : (M).V) :
    coefficientMap Z hP σ e (ρ (M).action u y) = ρ σ u (coefficientMap Z hP σ e y) := by
  apply enveloping_intertwine
  intro x y
  change ε (i ((M).action x y)) = σ x (ε (i y))
  rw [cofreeInclusion_action, CofreeLieAction.counit_intertwines]

/-- If the translates of the inducing evaluation separate vectors in the
coefficient module, the rational right adjoint embeds in that coefficient
module as a Lie algebra module. -/
theorem coefficientMap_injective
    (hsep : ∀ h : H, (∀ u : U, e (ρ σ u h) = 0) → h = 0) :
    Function.Injective (coefficientMap Z hP σ e) := by
  let C := EnvelopingCoaction.comodule P.adjoint hP
  let E := EnvelopingCoaction.extendAction (B := A) (ρ σ)
  have hρ : ρ d = E.comp D := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change ρ d (UniversalEnvelopingAlgebra.ι ℂ x) = E (D (UniversalEnvelopingAlgebra.ι ℂ x))
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply cofreeInclusion_injective Z hP σ e LinearMap.id
  rw [map_zero]
  let t := i x
  change t = 0
  have hD (u : U) : e.rTensor A (E (D u) t) = 0 := by
    change e.rTensor A ((E.comp D) u t) = 0
    rw [← hρ, ← enveloping_intertwine (i) (cofreeInclusion_action Z hP σ e LinearMap.id)]
    have h := counit_cofreeTensor Z hP σ e LinearMap.id (ρ (M).action u x)
    change Z.coact (e (coefficientMap Z hP σ e (ρ (M).action u x))) =
      e.rTensor A (i (ρ (M).action u x)) at h
    simp only [coefficientMap_enveloping, hx, map_zero] at h
    exact h.symm
  have hmul (b : A) (w : U ⊗[ℂ] A) : shift U b w = (1 ⊗ₜ[ℂ] b) * w := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul u a => simp [shift, LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  have heval₁ (b : A) (w : H ⊗[ℂ] A) : E (1 ⊗ₜ[ℂ] b) w = shift H b w := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul v a =>
      rw [EnvelopingCoaction.extendAction_eq_combine, tensorCombine_tmul_tmul, LinearMap.rTensor_tmul]
      simp [shift, LinearMap.lTensor_tmul, TensorProduct.lift.tmul]
  have hshift (b : A) (w : H ⊗[ℂ] A) :
      e.rTensor A (shift H b w) = shift Z.V b (e.rTensor A w) := by
    change TensorProduct.map e LinearMap.id (TensorProduct.map LinearMap.id _ w) =
      TensorProduct.map LinearMap.id _ (TensorProduct.map e LinearMap.id w)
    simp only [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp]
  have hzero (w : U ⊗[ℂ] A) : e.rTensor A (E (extendCoaction C w) t) = 0 := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u w hu hw => simp only [map_add, LinearMap.add_apply, hu, hw, zero_add]
    | tmul u b =>
      rw [extendCoaction_tmul]
      change e.rTensor A (E (shift U b (D u)) t) = 0
      rw [hmul, map_mul, Module.End.mul_apply, heval₁, hshift, hD, map_zero]
  have heval (u : U) (w : H ⊗[ℂ] A) : E (u ⊗ₜ[ℂ] (1 : A)) w = (ρ σ u).rTensor A w := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul v b =>
      rw [EnvelopingCoaction.extendAction_eq_combine, tensorCombine_tmul_tmul,
        LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lift.tmul, one_mul]
      rfl
  have hz (u : U) : (e.comp (ρ σ u)).rTensor A t = 0 := by
    have hh := hzero ((HopfAlgebra.antipode ℂ).lTensor U (C.coact u))
    rwa [extendCoaction_antipode_coact, heval, ← LinearMap.rTensor_comp_apply] at hh
  apply CompactHecke.tensor_eq_of_components
  intro f
  rw [map_zero]
  apply hsep
  intro u
  have hf := congrArg (LinearMap.tensorComponent f) (hz u)
  change LinearMap.tensorComponent f (TensorProduct.map (e.comp (ρ σ u)) LinearMap.id t) = _ at hf
  simpa only [LinearMap.tensorComponent_map, LinearMap.comp_id, LinearMap.comp_apply, map_zero] using hf

end ClassicalFPP.RationalAdjunction
