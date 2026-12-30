import Upq.IncomingForm

/-! # The form on the image of the two lowerings -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
open Interlacing
variable {n : ℕ} {E U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]

/-- Identities to be verified in the ambient compact representation. -/
structure ColumnForm [AddCommGroup E] [Module ℂ E] (A : Order n) (x : Row)
    (π : Fin n → Module.End ℂ (Double E)) (p : Interlacing (Module.End ℂ E))
    (B : Module.End ℂ E) (Φ : Double E →ₗ[ℂ] U) (H : Module.End ℂ U) : Prop where
  radical : ∀ z, B z = 0 → H (Φ (p.second z)) = 0
  symmetric : ∀ u v, ⟪H (Φ u),Φ v⟫_ℂ = ⟪Φ u,H (Φ v)⟫_ℂ
  paired : ∀ u v, ⟪H (Φ (p.K u)),Φ v⟫_ℂ = ⟪Φ u,H (Φ (p.K v))⟫_ℂ
  return_pair : ∀ u v,
    ⟪H (Φ (A.radialReturn π p.K A.ν (A.distance x.γ) x.radius u)),Φ v⟫_ℂ =
    ⟪Φ u,H (Φ (A.radialReturn π p.K A.ν (A.distance x.γ) x.radius v))⟫_ℂ
  return_sign : ∀ u,
    0 ≤ (⟪H (Φ (A.radialReturn π p.K A.ν (A.distance x.γ) x.radius u)),Φ u⟫_ℂ).re

variable [FiniteDimensional ℂ U] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {A : Order n} {x : Row} {π : Fin n → Module.End ℂ (Double E)}
  {p : Interlacing (Module.End ℂ E)} {B : Module.End ℂ E}
  {Φ : Double E →ₗ[ℂ] U} {H : Module.End ℂ U}

theorem ColumnForm.positive (h : ColumnForm (E := E) A x π p B Φ H)
    (h₀ : ∀ G, Incoming (E := E) A x π p B G → DirectSign (E := E) G)
    (z : E) : 0 ≤ (⟪H (Φ (direct z)),Φ (direct z)⟫_ℂ).re := by
  let G := adjoint Φ ∘ₗ H ∘ₗ Φ
  have hg : Incoming (E := E) A x π p B G := by
    refine ⟨fun z hz ↦ ?_,fun u v ↦ ?_,fun u v ↦ ?_,fun u v ↦ ?_,fun u ↦ ?_⟩
    · simp only [G,comp_apply,h.radical z hz,map_zero]
    · simp only [G,comp_apply,adjoint_inner_left,adjoint_inner_right,h.symmetric]
    · simp only [G,Module.End.mul_apply,comp_apply,adjoint_inner_left,adjoint_inner_right,h.paired]
    · simp only [G,Module.End.mul_apply,comp_apply,adjoint_inner_left,adjoint_inner_right,h.return_pair]
    · simpa only [G,Module.End.mul_apply,comp_apply,adjoint_inner_left] using! h.return_sign u
  have e := h₀ G hg z
  simp only [G,comp_apply,adjoint_inner_left] at e
  exact e

end Upq.Angular
