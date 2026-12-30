import Upq.PositiveSection

/-! # Transferring nonnegativity through a common linear map -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {P Q : Module.End ℂ V} {U J : Module.End ℂ W}

theorem positive_images (hp : P.IsPositive) (hq : Q.IsPositive) (f : V →ₗ[ℂ] W)
    (hu : ∀ x y, ⟪U (f x),f y⟫_ℂ = ⟪f x,U (f y)⟫_ℂ)
    (hu' : ∀ x, 0 ≤ (⟪U (f x),f x⟫_ℂ).re)
    (hj : ∀ x y, ⟪J (f x),f y⟫_ℂ = ⟪f x,J (f y)⟫_ℂ)
    (hk : ∀ x, P x = 0 → U (f x) = 0)
    (hs : ∀ x, ∃ y, P y = Q x ∧ U (f y) = J (f x)) :
    ∀ x, 0 ≤ (⟪J (f x),f x⟫_ℂ).re := by
  let g (A : Module.End ℂ W) := adjoint f ∘ₗ A ∘ₗ f
  have h (A : Module.End ℂ W) (x y : V) : ⟪g A x,y⟫_ℂ = ⟪A (f x),f y⟫_ℂ :=
    adjoint_inner_left f y (A (f x))
  have h' (A : Module.End ℂ W) (x y : V) : ⟪x,g A y⟫_ℂ = ⟪f x,A (f y)⟫_ℂ :=
    adjoint_inner_right f x (A (f y))
  have hU : (g U).IsPositive := ⟨fun x y ↦ by rw [h,h',hu],fun x ↦ by rw [h]; exact hu' x⟩
  have hJ : (g J).IsSymmetric := fun x y ↦ by rw [h,h',hj]
  have hp' := positive_solve hp hq hU hJ
    (fun x hx ↦ by rw [show g U x = adjoint f (U (f x)) from rfl,hk _ hx,map_zero])
    (fun x ↦ by
      obtain ⟨y,he,he'⟩ := hs x
      exact ⟨y,he,congrArg (adjoint f) he'⟩)
  intro x
  rw [← h]
  exact hp'.2 x

end Upq.Hermitian
