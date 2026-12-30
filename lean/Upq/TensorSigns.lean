import Upq.GramQuotient
import Upq.PositiveCover
import Upq.PositiveTranslate
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! # Products of positive operators in the presence of radicals -/

noncomputable section
open LinearMap
open scoped InnerProductSpace TensorProduct ComplexOrder
namespace Upq.Hermitian
variable {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
  [InnerProductSpace ℂ V] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P Q : Module.End ℂ V} {R : Module.End ℂ W}

theorem positive_product (hp : P.IsPositive) (hq : Q.IsPositive)
    (hs : (P*Q).IsSymmetric) : (P*Q).IsPositive := by
  apply positive_of_cover hp hs (ker_of_range hs hp.1 (range_comp_le_range _ _))
  intro s hs x
  obtain ⟨y,rfl⟩ := translate_onto (K := Q) hs (fun v ↦ hq.2 v) x
  exact ⟨y,by simp only [LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
    Module.End.mul_apply,map_add,map_smul]⟩

theorem positive_tensor (hp : P.IsPositive) (hr : R.IsPositive) :
    (TensorProduct.map P R).IsPositive := by
  obtain ⟨n,f,hf⟩ := gram hp
  obtain ⟨m,g,hg⟩ := gram hr
  have h₁ : P = adjoint f ∘ₗ f := by
    apply LinearMap.ext
    intro x
    exact ext_inner_right ℂ (fun y ↦ by rw [comp_apply,adjoint_inner_left,hf])
  have h₂ : R = adjoint g ∘ₗ g := by
    apply LinearMap.ext
    intro x
    exact ext_inner_right ℂ (fun y ↦ by rw [comp_apply,adjoint_inner_left,hg])
  rw [h₁,h₂,TensorProduct.map_comp,← TensorProduct.adjoint_map]
  exact isPositive_adjoint_comp_self _

omit [FiniteDimensional ℂ V] in
theorem nonnegative_multiple (hp : P.IsPositive) {r : ℝ} (hr : 0 ≤ r) :
    ((r:ℂ) • P).IsPositive := hp.smul_of_nonneg (by exact_mod_cast hr)

end Upq.Hermitian
