import Upq.PencilBoundary
import Upq.ProductIntersection

/-! # Two factors in Lemma 7.4 -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {M J : Module.End ℂ V} {B : ℝ → Module.End ℂ V} {F : V →ₗ[ℂ] W}

omit [FiniteDimensional ℂ V] in
theorem involution_positive (hj : J.IsSymmetric) (hj' : ∀ x, J (J x) = x) :
    (1 + J).IsPositive := by
  have hs : (1 + J).IsSymmetric := IsSymmetric.one.add hj
  refine ⟨hs,?_⟩
  intro x
  let y := (1 + J) x
  have he : (1 + J) y = y + y := by
    simp only [y,LinearMap.add_apply,Module.End.one_apply,map_add,hj']
    abel
  have hq : 0 ≤ (⟪y,y⟫_ℂ).re := inner_self_nonneg (𝕜 := ℂ) (x := y)
  have h : ⟪y,y⟫_ℂ = ⟪y + y,x⟫_ℂ := (hs y x).symm.trans (by rw [he])
  rw [h,inner_add_left,Complex.add_re] at hq
  change 0 ≤ (⟪y,x⟫_ℂ).re
  linarith

theorem two_product (h : Interchange M J B) (hj : ∀ x, J (J x) = x)
    (hs : (M * B 1 * (1 + J)).IsSymmetric) : (M * B 1 * (1 + J)).IsPositive := by
  apply (intersection h.positive (involution_positive h.symm hj) (h.adj 1) hs).mpr
  intro x hx
  apply h.boundary hx.1
  obtain ⟨y,hy⟩ := hx.2
  rw [← hy,LinearMap.add_apply,Module.End.one_apply,map_add,hj,add_comm]

omit [FiniteDimensional ℂ V] in
theorem involution_zero (hm : M.IsPositive)
    (hj' : ∀ x, J (J x) = x) (hb : ∀ x, B 0 x = J (M (J x))) :
    ∀ p ∈ M.range, B 0 p = 0 → square J p = 0 := by
  rintro _ ⟨x,rfl⟩ he
  have h : M (J (M x)) = 0 := by rw [hb] at he; rw [← hj' (M _),he,map_zero]
  rw [square,pairRe,← hm.1,h,inner_zero_left,Complex.zero_re]

end Upq.Hermitian
