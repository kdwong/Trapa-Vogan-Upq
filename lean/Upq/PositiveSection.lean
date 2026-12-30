import Upq.ProductIntersection

/-! # A positive inverse on the image of a possibly singular form -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {P Q U J : Module.End ℂ V}

theorem positive_section (hp : P.IsPositive) :
    ∃ D : Module.End ℂ V, D.IsPositive ∧ ∀ x, P (D (P x)) = P x := by
  let M := P.range
  obtain ⟨f,A,hf,ha,he⟩ := inverse_form hp (show M ≤ P.range from le_rfl)
  let D := M.subtype ∘ₗ A.toLinearMap ∘ₗ adjoint M.subtype
  have hD (x y : V) : ⟪D x,y⟫_ℂ = ⟪A.toLinearMap (adjoint M.subtype x),
      adjoint M.subtype y⟫_ℂ := by
    rw [adjoint_inner_right]
    rfl
  refine ⟨D,⟨?_,?_⟩,?_⟩
  · intro x y
    rw [hD,ha.1,adjoint_inner_left]
    rfl
  · intro x
    rw [hD]
    exact ha.2 _
  · intro x
    change P (M.subtype (A (adjoint M.subtype (P x)))) = P x
    rw [he,projected hp.1 (show P.range ≤ M from le_rfl)]
    rw [hf]
    have h : adjoint M.subtype (P x) = ⟨P x,mem_range_self P x⟩ := by
      apply ext_inner_left ℂ
      intro y
      rw [adjoint_inner_right]
      rfl
    rw [h]

theorem positive_solve (hp : P.IsPositive) (hq : Q.IsPositive) (hu : U.IsPositive)
    (hj : J.IsSymmetric) (hk : ∀ x, P x = 0 → U x = 0)
    (hs : ∀ x, ∃ y, P y = Q x ∧ U y = J x) : J.IsPositive := by
  obtain ⟨D,hd,he⟩ := positive_section hp
  have eq : J = U * D * Q := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,h₁,h₂⟩ := hs x
    rw [Module.End.mul_apply,Module.End.mul_apply,← h₁,← h₂]
    exact (sub_eq_zero.mp ((map_sub U _ _).symm.trans (hk _ (by rw [map_sub,he,sub_self])))).symm
  rw [eq] at hj ⊢
  exact triple hu hd hq hj

end Upq.Hermitian
