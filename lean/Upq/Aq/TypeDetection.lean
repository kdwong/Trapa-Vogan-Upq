import Upq.Aq.SeriesSupport
import ClassicalFPP.ExactCompactMultiplicities

/-! # Detecting a simple constituent by a compact type -/

noncomputable section
open ClassicalFPP CategoryTheory ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
namespace Upq.Aq.Pf
variable {p q : ℕ} {G : UnitaryPair p q} {μ : Dominant p q}
  {X Y Z : Representations.{0} G.pair} {A : Virtual G}

theorem ExactPair.occurs {i : Y ⟶ X} {f : X ⟶ Z} (s : ExactPair i f)
    (ho : G.Occurs X μ) : G.Occurs Y μ ∨ G.Occurs Z μ := by
  let := X.coaction
  let := Y.coaction
  let := Z.coaction
  let := (G.rep μ).action
  let j := toComoduleHom (morphism_intertwines i)
  let g := toComoduleHom (morphism_intertwines f)
  obtain ⟨a,ha⟩ := ho
  by_cases he : (g.comp a).toLinearMap = 0
  · have h := compactMultiplicity_exact_at_middle (U := Fin (G.rep μ).dim → ℂ)
      G.algebraic.linearReductivity j g (LinearMap.exact_iff.mpr s.exact.symm)
    have hz : postcompose g a = 0 :=
      TauCeti.Comodule.Hom.ext fun v ↦ LinearMap.congr_fun he v
    obtain ⟨b,rfl⟩ := (h a).mp hz
    left
    exact ⟨b,fun hb ↦ ha (show (linearMap i).comp b.toLinearMap = 0 by
      rw [hb,LinearMap.comp_zero])⟩
  exact Or.inr ⟨_,he⟩

theorem Series.detect (h : Series G X A) (ho : G.Occurs X μ) :
    ∃ T : SimpleObject G, G.Occurs T.val μ ∧ T.val.IsSubquotient X := by
  induction h with
  | nil hz =>
    obtain ⟨f,hf⟩ := ho
    exact (hf (LinearMap.ext fun _ ↦ hz.elim _ _)).elim
  | @cons X Y A U i f hi hf he _ ih =>
    rcases (show ExactPair i f from ⟨hi,hf,he⟩).occurs ho with hy|hu
    · obtain ⟨T,ht,N,j,g,hj,hg⟩ := ih hy
      exact ⟨T,ht,N,j ≫ i,g,hi.comp hj,hg⟩
    exact ⟨U,hu,X,𝟙 _,f,Function.injective_id,hf⟩

theorem Series.in_both (h : Series G Y A) (hs : X.IsSubquotient Y) (ho : G.Occurs X μ) :
    ∃ T : SimpleObject G, G.Occurs T.val μ ∧ T.val.IsSubquotient X ∧ T.val.IsSubquotient Y := by
  obtain ⟨N,i,f,hi,hf⟩ := hs
  have s : ExactPair i (cokernelProjection i) :=
    ⟨hi,cokernelProjection_surjective _,(ker_cokernelProjection i).symm⟩
  obtain ⟨B,C,hB,hC,rfl⟩ := s.cut h
  obtain ⟨D,E,hD,hE,rfl⟩ := (ExactPair.kernel f hf).cut hB
  obtain ⟨T,ht,hx⟩ := hE.detect ho
  have he := (hE.subquotient_iff T).mp hx
  have hl : E ≤ D + E + C :=
    (le_add_of_nonneg_left hD.nonneg).trans (le_add_of_nonneg_right hC.nonneg)
  exact ⟨T,ht,hx,(h.subquotient_iff T).mpr
    (ne_of_gt ((lt_of_le_of_ne (hE.nonneg _) he.symm).trans_le (hl _)))⟩

end Upq.Aq.Pf
end
