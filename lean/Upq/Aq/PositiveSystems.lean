import Upq.ExchangeTies

/-! # Independence of the choice of a real parabolic in the closed chamber -/

noncomputable section
open ClassicalFPP CategoryTheory Equiv
open scoped Classical TensorProduct
namespace Upq
open Aq.Pf.Isotropic Angular
variable {p q : ℕ} {G : UnitaryPair p q} {M N X : Representations.{0} G.pair}
  {γ : Weight q} {ν : Fin q → ℝ} {σ τ : Perm (Fin q)}

namespace Aq.Pf.Isotropic

/-- The normalized principal series, with trivial representation of the
residual compact factor, in the indicated order of the isotropic lines. -/
def Principal (G : UnitaryPair p q) (M : Representations.{0} G.pair)
    (γ : Weight q) (ν : Fin q → ℝ) (σ : Perm (Fin q)) : Prop :=
  ∃ a : Axes p q, Nonempty (Induced (G := G) a σ
    (Fibre.principal σ γ (2 • ν) (Space.unitType (p-q))) M)

theorem Principal.unique (h : Principal G M γ ν σ) (k : Principal G N γ ν σ) :
    Nonempty (M ≅ N) := by
  obtain ⟨_,⟨H⟩⟩ := h
  obtain ⟨_,⟨K⟩⟩ := k
  exact H.iso K

theorem principal (F : G.Flag M γ ν σ) : Principal G M γ ν σ :=
  ⟨F.a,principal_line F⟩

end Aq.Pf.Isotropic

theorem UnitaryPair.Flag.iso_of_chamber (F : G.Flag M γ ν σ)
    (H : Aq.Pf.Isotropic.Principal G N γ ν τ)
    (hσ : Antitone (ν ∘ σ)) (hτ : Antitone (ν ∘ τ)) : Nonempty (M ≅ N) := by
  obtain ⟨B⟩ := F.reorder hσ hτ
  exact (principal B).unique H

/-- Permuting equal exponents, including zeros, preserves the entire
induced module. No change of the angular characters is required. -/
theorem UnitaryPair.Flag.ties (F : G.Flag M γ ν σ) (F' : G.Flag N γ ν τ)
    (hσ : Antitone (ν ∘ σ)) (hτ : Antitone (ν ∘ τ)) :
    Nonempty (M ≅ N) :=
  F.iso_of_chamber (principal F') hσ hτ

open Representations

theorem subquotient_of_iso (e : N ≅ M) (h : X.IsSubquotient N) : X.IsSubquotient M := by
  obtain ⟨B,i,k,h₁,h₂⟩ := h
  exact ⟨B,i ≫ e.hom,k,(injective_of_mono e.hom).comp h₁,h₂⟩

end Upq

end
