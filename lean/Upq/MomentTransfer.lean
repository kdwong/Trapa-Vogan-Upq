import Upq.PowersPairing
import Upq.CyclicImage

/-! # Transfer of nonnegativity from equality of matrix coefficients -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V W I : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem moment_transfer {S : Submodule ℂ V} {T : Submodule ℂ W}
    {A K P : Module.End ℂ V} {B Q : Module.End ℂ W} {F : V →ₗ[ℂ] W}
    (hc : Generates S K P) (hs : ∀ x ∈ S, P x ∈ S) (ht : ∀ y ∈ T, Q y ∈ T)
    (hk : ∀ x ∈ S, K x ∈ S) (hf : ∀ x ∈ S, F x ∈ T)
    (ha : Compatible S A P) (hb : Compatible T B Q)
    (mom : ∀ (m : ℕ), ∀ x ∈ S, ∀ y ∈ S,
      ⟪A ((P^m) (K x)),K y⟫_ℂ = ⟪B ((Q^m) (F x)),F y⟫_ℂ)
    (hp : ∀ y ∈ T, 0 ≤ (⟪B y,y⟫_ℂ).re) : ∀ x ∈ S, 0 ≤ (⟪A x,x⟫_ℂ).re := by
  let f : ℕ × S → V := fun i ↦ (P^i.1) (K i.2.val)
  let g : ℕ × S → W := fun i ↦ (Q^i.1) (F i.2.val)
  have he (i j : ℕ × S) : ⟪A (f i),f j⟫_ℂ = ⟪B (g i),g j⟫_ℂ := by
    unfold f g
    rw [ha.powers hs (hk _ i.2.property) (hk _ j.2.property),
      hb.powers ht (hf _ i.2.property) (hf _ j.2.property)]
    exact mom _ _ i.2.property _ j.2.property
  have h₁ (i : ℕ × S) : f i ∈ S := powers_mem hs (hk _ i.2.property) i.1
  have h₂ (i : ℕ × S) : g i ∈ T := powers_mem ht (hf _ i.2.property) i.1
  have hle : S ≤ JointSpan.left f g := by
    apply hc
    · rintro x ⟨y,h⟩
      exact (h.mem h₁ h₂).1
    · intro x hx
      refine ⟨F x,?_⟩
      simpa only [f,g,pow_zero,Module.End.one_apply] using
        JointSpan.basic (f := f) (g := g) (0,⟨x,hx⟩)
    · rintro x ⟨y,h⟩
      refine ⟨Q y,h.stable ?_⟩
      intro i
      simpa only [f,g,pow_succ',Module.End.mul_apply] using
        JointSpan.basic (f := f) (g := g) (i.1+1,i.2)
  intro x hx
  obtain ⟨y,h⟩ := hle hx
  rw [JointSpan.pairing he h h]
  exact hp y (h.mem h₁ h₂).2

end Upq.Hermitian
