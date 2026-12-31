import Upq.Aq.TensorGeneration

/-! # The finite contragredient of a tensor product -/

noncomputable section
open Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace Upq.Aq.TensorLength
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K g W V : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V} {π : Representation ℂ K W}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} {τ : g →ₗ⁅ℂ⁆ Module.End ℂ W}

set_option quotPrecheck false
local notation "Vs" => (finitePart ρ.dual).toSubmodule
local notation "Ts" => (finitePart (π.tprod ρ).dual).toSubmodule

open TensorProduct

/-- Contracting a finite functional on W ⊗ V at a vector of W gives a
finite functional on V. -/
private theorem slice (u : Ts) (w : W) : curry u.val w ∈ Vs := by
  obtain ⟨f,S,hf,hS⟩ := u
  let F : S.toSubmodule ⊗[ℂ] W →ₗ[ℂ] Module.Dual ℂ V := TensorProduct.lift
    { toFun z := curry z.val
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  have eq (a : S.toSubmodule) (b v) : F (a ⊗ₜ[ℂ] b) v = a.val (b ⊗ₜ[ℂ] v) := rfl
  let B : Subrepresentation ρ.dual := ⟨F.range,by
    rintro k _ ⟨t,rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]; exact F.range.zero_mem
    | add _ _ hi hj => rw [map_add,map_add]; exact F.range.add_mem hi hj
    | tmul a b =>
      refine ⟨S.toRepresentation k a ⊗ₜ[ℂ] π k b,LinearMap.ext fun v ↦ ?_⟩
      rw [eq]
      change a.val ((π.tprod ρ) k⁻¹ (π k b ⊗ₜ[ℂ] v)) = F (a ⊗ₜ[ℂ] b) (ρ k⁻¹ v)
      rw [Representation.tprod_apply,TensorProduct.map_tmul,← Module.End.mul_apply,← map_mul,
        inv_mul_cancel,map_one,Module.End.one_apply,eq]⟩
  exact ⟨B,⟨(⟨f,hf⟩ : S.toSubmodule) ⊗ₜ[ℂ] w,rfl⟩,Module.Finite.range F⟩

private def slices : Ts →ₗ[ℂ] W →ₗ[ℂ] Vs where
  toFun u := (curry u.val).codRestrict _ (slice u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem slices_injective :
    Function.Injective (slices (π := π) (ρ := ρ)) := by
  intro f g he
  exact Subtype.ext (TensorProduct.ext' fun w v ↦
    DFunLike.congr_fun (congrArg Subtype.val (DFunLike.congr_fun he w)) v)

variable (h : IsGKModule P ρ σ) (k : IsGKModule P π τ)
local notation "E" => dualTensorHomEquiv ℂ W Vs

private theorem evaluation (z : g) (t : Module.Dual ℂ W ⊗[ℂ] Vs) (w : W) :
    E (diagonal (negativeTranspose τ) (dualLie h) z t) w =
      dualLie h z (E t w) - E t (τ z w) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add _ _ hi hj =>
    simp only [map_add,LinearMap.add_apply,hi,hj]
    abel
  | tmul f v =>
    rw [diagonal_tmul,map_add,LinearMap.add_apply]
    change (-f (τ z w)) • v + (f w) • (dualLie h z v) =
      dualLie h z (f w • v) - f (τ z w) • v
    rw [map_smul,sub_eq_neg_add]
    exact congrArg (· + f w • (dualLie h z v)) (neg_smul (f (τ z w)) v)

theorem dual_tensor [Module.Finite ℂ g] (ha : IsFinitelyGeneratedLieAction (dualLie h)) :
    IsFinitelyGeneratedLieAction (dualLie (tensor k h)) := by
  let i := (E).symm.toLinearMap.comp (slices (π := π) (ρ := ρ))
  have hi : Function.Injective i := (E).symm.injective.comp slices_injective
  apply lie_generation_of_embedding (generated (negativeTranspose τ) ha) i hi
  intro z f
  apply (E).injective
  apply LinearMap.ext
  intro w
  rw [evaluation]
  simp only [i,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  change -f.val (diagonal τ σ z (w ⊗ₜ[ℂ] v)) =
    -f.val (w ⊗ₜ[ℂ] σ z v) - f.val (τ z w ⊗ₜ[ℂ] v)
  rw [diagonal_tmul,map_add]
  abel

end Upq.Aq.TensorLength
end
