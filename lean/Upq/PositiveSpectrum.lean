import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylOperatorPositivity
import Upq.GramQuotient

/-! # Exclusion of negative eigenvalues and passage to a quotient -/

noncomputable section
namespace Upq.Hermitian
open LinearMap
open scoped InnerProductSpace ComplexConjugate

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {T : Module.End ℂ V} {R : Module.End ℂ W}

def RegularBelow (T : Module.End ℂ V) : Prop :=
  ∀ t : ℝ, t < 0 → Function.Surjective (T - (t : ℂ) • (1 : Module.End ℂ V))

theorem RegularBelow.quotient (h : RegularBelow T) (F : V →ₗ[ℂ] W)
    (hs : Function.Surjective F) (he : ∀ x, R (F x) = F (T x)) : RegularBelow R := by
  intro t ht y
  obtain ⟨z,rfl⟩ := hs y
  obtain ⟨x,hx⟩ := h t ht z
  refine ⟨F x,?_⟩
  rw [← hx]
  simp [he]

section Inner
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {A B C : Module.End ℂ E}

theorem positive_of_regular (ha : A.IsSymmetric) (h : RegularBelow A) : A.IsPositive := by
  apply Langlands.RealCoveringGroups.isPositive_of_nonnegative_eigenvalues _ ha
  intro t ht
  exact le_of_not_gt fun hn ↦ ht (Module.End.eigenspace_def.trans
    (LinearMap.ker_eq_bot.mpr (LinearMap.injective_iff_surjective.mpr (h t hn))))

theorem regular_product (hb : B.IsPositive) (hc : C.IsPositive) : RegularBelow (B*C) := by
  intro t ht
  apply LinearMap.injective_iff_surjective.mp
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  have he : B (C x) = (t : ℂ) • x := sub_eq_zero.mp (mem_ker.mp hx)
  have hp : 0 ≤ (⟪B (C x),C x⟫_ℂ).re := hb.2 _
  rw [he,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul] at hp
  have hc₁ : 0 ≤ (⟪C x,x⟫_ℂ).re := hc.2 _
  rw [← hc.1 x x] at hp
  have hz : C x = 0 := null hc (le_antisymm (nonpos_of_mul_nonneg_right hp ht) hc₁)
  rw [hz,map_zero] at he
  exact (smul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast ht.ne)

end Inner
end Upq.Hermitian
