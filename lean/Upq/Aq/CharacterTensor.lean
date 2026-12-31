import Upq.Aq.CharacterTrace

/-! # Tensor products with a simultaneous eigenbasis -/

noncomputable section
open Finset
open scoped Classical
namespace Upq.Aq.Pf.WeylTensor
variable {α : Type}
open LinearMap
variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

open scoped TensorProduct
variable {ι : Type} [Fintype ι]

private theorem tensor_trace [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (b : Module.Basis ι ℂ W) (A : ι → Module.End ℂ V) (B : Module.End ℂ (V ⊗[ℂ] W))
    (h : ∀ i v, B (v ⊗ₜ[ℂ] b i) = A i v ⊗ₜ[ℂ] b i) :
    trace ℂ _ B = ∑ i, trace ℂ _ (A i) := by
  let j := fun i ↦ (TensorProduct.mk ℂ V W).flip (b i)
  let r := fun i ↦ (TensorProduct.rid ℂ V).toLinearMap.comp ((b.coord i).lTensor V)
  have hj (i v) : j i v = v ⊗ₜ[ℂ] b i := rfl
  have hr (i v w) : r i (v ⊗ₜ[ℂ] w) = b.repr w i • v := by simp [r]
  have he : ∑ i, (j i).comp (r i) = LinearMap.id := by
    apply TensorProduct.ext'
    intro v w
    simp only [LinearMap.sum_apply,comp_apply,hj,hr,TensorProduct.smul_tmul,← TensorProduct.tmul_sum,
      b.sum_repr,id_apply]
  have e : B = ∑ i, (B.comp (j i)).comp (r i) := by
    apply LinearMap.ext
    intro w
    have hs := LinearMap.congr_fun he w
    simp only [LinearMap.sum_apply,comp_apply,id_apply] at hs ⊢
    rw [← _root_.map_sum,hs]
  conv_lhs => rw [e,map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [trace_comp_comm' (r i)]
  congr 1
  ext v
  simp [comp_apply,hj,h,hr]

theorem IsCharacter.tensor [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {A : α → Module.End ℂ V} {F : RingOf α} (hA : IsCharacter A F)
    (B : α → Module.End ℂ (V ⊗[ℂ] W))
    (b : Module.Basis ι ℂ W) (x : ι → α → ℤ)
    (h : ∀ a i v, B a (v ⊗ₜ[ℂ] b i) = (A a v + (x i a : ℂ) • v) ⊗ₜ[ℂ] b i) :
    IsCharacter B (F * ∑ i, AddMonoidAlgebra.single (x i) 1) := by
  intro l
  simp only [mul_sum,map_sum,moment_translate,hA _]
  symm
  apply tensor_trace b
  intro i v
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [show operators B (a::l) = (B a.1 + a.2 • LinearMap.id) * operators B l from rfl,
      show operators A (translate (x i) (a::l)) =
        (A a.1 + ((x i a.1:ℂ) + a.2) • LinearMap.id) * operators A (translate (x i) l) from rfl]
    simp only [Module.End.mul_apply,LinearMap.add_apply,LinearMap.smul_apply,id_apply,ih,h,
      add_smul,TensorProduct.add_tmul,TensorProduct.smul_tmul',add_assoc]

end Upq.Aq.Pf.WeylTensor
end
