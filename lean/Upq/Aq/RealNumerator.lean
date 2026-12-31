import Upq.Aq.RealCharacter
import Upq.Aq.WeylTransport

/-! # The residual Weyl denominator in real parabolic induction -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

abbrev enlarge (q : ℕ) (τ : Perm (Fin h)) : Perm (AllSlots q h) :=
  Perm.sumCongr (1 : Perm (Pos q)) τ

theorem residual_perms (x : AllSlots q h → ℤ) :
    numerator blocks x = ∑ τ : Perm (Fin h),
      AddMonoidAlgebra.single (x ∘ enlarge q τ) (τ.sign : ℤ) := by
  unfold numerator
  symm
  refine Fintype.sum_of_injective (enlarge q) ?_ _ _ ?_ ?_
  · intro τ υ he
    apply Equiv.ext
    intro i
    exact Sum.inr.inj (DFunLike.congr_fun he (.inr i))
  · intro π hp
    apply if_neg
    intro hc
    apply hp
    have hf (i : Pos q) : π (.inl i) = .inl i := by
      have := hc (.inl i)
      cases he : π (.inl i) <;> simp [he,blocks] at this ⊢
      exact this
    have hm : π ∈ (Perm.sumCongrHom (Pos q) (Fin h)).range := by
      apply Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
      rintro _ ⟨i,rfl⟩
      exact ⟨i,(hf i).symm⟩
    obtain ⟨⟨ρ,τ⟩,rfl⟩ := hm
    have he : ρ = 1 := by ext i; exact Sum.inl.inj (hf i)
    subst ρ
    exact ⟨τ,rfl⟩
  · intro τ
    rw [if_pos (show ∀ i : AllSlots q h, blocks (enlarge q τ i) = blocks i by rintro (i|j) <;> rfl)]
    simp [enlarge,Perm.sign_sumCongr]

private def liftEntry (p : ℕ) (x : AllSlots q h → ℤ) (u : Weight h) :=
  fill x (fun i ↦ u i + ((p:ℤ)-1-i.val))

/-- Multiplication by the shifted denominator turns the ordinary
character of the fibre into its regular Weyl numerator. -/
theorem fibre_numerator (σ : Perm (Fin q)) (hx : Antitone (remaining p x)) :
    fibreCharacter p σ x * numerator blocks (offset p σ) = numerator blocks x := by
  rw [residual_perms,residual_perms]
  refine weyl_transport (residual_simple hx) (residual_support p x) (fill (raw p σ x))
    (fun τ ↦ offset p σ ∘ enlarge q τ) (fun τ ↦ x ∘ enlarge q τ) (liftEntry p x) ?_ ?_
  · intro a τ
    funext i
    rcases i with (i|j)
    · simp [fill,liftEntry,raw,enlarge]
    · simp [fill,liftEntry,enlarge,offset,CompactCharacter.shift,CompactCharacter.positions]
      ring
  intro τ
  funext i
  rcases i with (i|j)
  · rfl
  · simp [liftEntry,fill,remaining,CompactCharacter.shift,CompactCharacter.positions,enlarge]
    ring

end Upq.Aq.Pf.Isotropic
end
