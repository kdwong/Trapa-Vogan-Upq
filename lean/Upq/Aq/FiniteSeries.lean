import Upq.Aq.SeriesExact
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.SubmoduleLieGeneration

/-! # Composition series under the descending chain condition -/

noncomputable section
open ClassicalFPP CategoryTheory Langlands.HarishChandra
open scoped Classical
namespace Upq.Aq.Pf
open Representations
variable {p q : ℕ} {G : UnitaryPair p q}
  {X Y Z : Representations.{0} G.pair}

theorem noetherian (hc : X.IsHarishChandra) :
    WellFounded ((· > ·) : Subrepresentation X.obj.ρ → _ → Prop) := by
  let := G.algebraic.pair.finite
  have hn := joint_noetherian X.compactAction hc.2.2
  rwa [X.joint_eq] at hn

theorem quotient_of_embedding (hc : X.IsHarishChandra) {i : Y ⟶ X}
    (hi : Function.Injective (linearMap i)) [Nontrivial Y.V] :
    Nonempty (G.SimpleQuotient Y) := by
  have := G.algebraic.pair.finite
  refine G.simpleQuotient_of_nontrivial Y (Y.isHarishChandra_iff.mpr ⟨?_,?_⟩) ‹_›
  · exact lie_generation_of_embedding (X.isHarishChandra_iff.mp hc).1 (linearMap i) hi
      (morphism_intertwines i).1
  exact admissible_of_subquotient G.algebraic.linearReductivity
    ⟨Y,i,𝟙 _,hi,Function.surjective_id⟩ (X.admissible hc)

/-- The two chain conditions give a finite composition series. -/
theorem series_of_artinian (hc : X.IsHarishChandra)
    (h : WellFounded ((· < ·) : Subrepresentation X.obj.ρ → _ → Prop)) :
    ∃ A, Series G X A := by
  suffices ∀ S : Subrepresentation X.obj.ρ, ∀ (Y : Representations.{0} G.pair) (i : Y ⟶ X),
      Function.Injective (linearMap i) → i.hom.hom.range _ _ = S → ∃ A, Series G Y A from
    this _ X (𝟙 _) Function.injective_id rfl
  intro S
  induction S using h.induction with
  | h S ih =>
    intro Y i hi he
    subst S
    rcases subsingleton_or_nontrivial Y.V with hy|hy
    · exact ⟨_,.nil hy⟩
    obtain ⟨Q⟩ := quotient_of_embedding hc hi
    let j := kernelInclusion Q.projection
    have s := ExactPair.kernel Q.projection Q.onto
    have hl : (j ≫ i).hom.hom.range _ _ < i.hom.hom.range _ _ := by
      refine ⟨?_,?_⟩
      · rintro _ ⟨v,rfl⟩
        exact ⟨linearMap j v,rfl⟩
      intro hle
      have := Q.simple.1
      obtain ⟨v,hv⟩ := exists_ne (0 : Q.Y.V)
      obtain ⟨w,rfl⟩ := Q.onto v
      obtain ⟨u,hu⟩ := hle (show linearMap i w ∈ i.hom.hom.range _ _ from ⟨w,rfl⟩)
      exact hv (hi (show linearMap i (linearMap j u) = linearMap i w from hu) ▸ s.zero u)
    obtain ⟨A,hA⟩ := ih _ hl _ (j ≫ i) (hi.comp s.inj) rfl
    exact ⟨_,.cons ⟨Q.Y,Q.hc,Q.simple⟩ j Q.projection s.inj s.onto s.exact hA⟩

end Upq.Aq.Pf
end
