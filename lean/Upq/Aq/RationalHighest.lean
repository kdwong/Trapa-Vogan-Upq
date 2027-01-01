import Upq.Aq.CommonHighest
import ClassicalFPP.RationalConnectedIntertwiners

/-! # Rational intertwiners from common highest vectors -/

noncomputable section
open ClassicalFPP TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
namespace Upq.Aq.Highest
attribute [local instance 100] LieRing.ofAssociativeRing
variable {L B U V : Type} [LieRing L] [LieAlgebra ℂ L] [CommRing B] [HopfAlgebra ℂ B]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  [AddCommGroup U] [Module ℂ U] [TauCeti.Comodule ℂ B U]
  [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]

/-- The indicated elements, together with the negative eigenspaces,
span the Lie algebra. -/
def Spanning (H : L) (P : L → Prop) : Prop :=
  ∀ S : Submodule ℂ L, (∀ X, P X → X ∈ S) →
    (∀ X (a : ℂ), 0 < a.re → ⁅H,X⁆ = -a • X → X ∈ S) → S = ⊤

theorem rational (hB : AlgebraicPointsSeparate B) (hr : IsLinearlyReductive.{0} B)
    (hc : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (e : AlgebraicGroupLieAlgebra ℂ B ≃ₗ⁅ℂ⁆ L)
    {H : L} {P : L → Prop} (hp : P H) (hs : Spanning H P)
    {u : U} {v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ∀ D : AlgebraicGroupLieAlgebra ℂ B, P (e D) →
      ∃ z : ℂ, lieAction U D u = z • u ∧ lieAction V D v = z • v) :
    Nontrivial (Hom ℂ B U V) := by
  have ha : Splits (lieAction (B := B) U) := ABPTV.lie_stable_complement hB hr hc
  have hb : Splits (lieAction (B := B) V) := ABPTV.lie_stable_complement hB hr hc
  obtain ⟨f,hf,he⟩ := intertwiner ha hb (e.symm H) hu hv
    (h _ (by rw [e.apply_symm_apply]; exact hp)) (by
      intro S h₁ h₂
      have ht : S.map e.toLinearEquiv.toLinearMap = ⊤ := by
        refine hs _ (fun x hx ↦ ⟨e.symm x,h₁ _ (h _ (by rwa [e.apply_symm_apply])),
          e.apply_symm_apply x⟩) ?_
        intro x a hpos hx
        refine ⟨e.symm x,h₂ _ _ hpos ?_,e.apply_symm_apply x⟩
        rw [← e.symm.map_lie,hx,map_smul]
      apply top_unique
      intro x _
      obtain ⟨y,hy,he⟩ := show e x ∈ S.map e.toLinearEquiv.toLinearMap by rw [ht]; trivial
      exact e.injective he ▸ hy)
  exact ⟨⟨f,colinear_of_lieIntertwining_of_connected hB hc f he⟩,0,
    fun h₀ ↦ hf (DFunLike.congr_fun h₀ u)⟩

end Upq.Aq.Highest
end
