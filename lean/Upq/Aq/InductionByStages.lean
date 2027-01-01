import Upq.Aq.StandardStages
import Upq.Aq.SignedSeparation

/-! # Induction in stages for a designated constituent -/

noncomputable section
open ClassicalFPP CategoryTheory Finset
open scoped Classical
namespace Upq.Aq
open Upq.Aq.Blocks
variable {p q : ℕ} {G : UnitaryPair p q} {X : Representations.{0} G.pair}
  {D : Blocks} {d : UnitaryBlockDatum p q}

/-- Transitivity for the constituent with the prescribed lowest type,
in the good range for the outer induction. The contents on each factor
are shifted by the outer half-sum. Their normalized inducing
characters, including all real exponents, are unchanged. -/
theorem External.inductionOfConstituents {I : Columns} {P : Parabolic G I}
    {Z : Representations.{0} P.pair} (ht : P.ThetaStable)
    (_hc : Z.IsHarishChandra) (hi : Z.IsIrreducible) (hd : d.IsValid)
    (t : Fin d.length → Fin I.length) (ho : Antitone t)
    (hg : ∀ j k, t j < t k → ∀ x ∈ (d.block j).signedCoordinateList,
      ∀ y ∈ (d.block k).signedCoordinateList, y < x)
    (hf : ∀ i, ∃ (a b : ℕ) (K : UnitaryPair a b) (T : Representations.{0} K.pair)
      (e : UnitaryBlockDatum a b), T.IsHarishChandra ∧ T.IsIrreducible ∧
        TensorFactor P Z i K T ∧ Designated e K T ∧ Bottom d I t i e)
    (he : Nonempty (X ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket P.N.degree).obj Z)) :
    ∃ T : Representations.{0} G.pair, T.IsHarishChandra ∧ T.IsIrreducible ∧
      Designated d G T ∧ T.IsSubquotient X := by
  obtain ⟨A,hA,rfl⟩ := Vogan.Data.recover hd
  have factor (i : Fin I.length) :
      ∃ (r s : ℕ) (K : UnitaryPair r s) (U : Representations.{0} K.pair)
        (u : Nest.Within P.layout i r s) (E : Vogan.Data r s) (ξ : Dominant r s),
        I[i].r = r ∧ I[i].s = s ∧ U.IsHarishChandra ∧ U.IsIrreducible ∧
        Function.Bijective (Multiplicity.evaluation u K U Z) ∧ E.Standard ∧
        ξ.val = E.weight ∧ K.Occurs U ξ ∧ K.coords.InInducedSeries E.datum U ∧
        Bottom A.datum I t i E.datum := by
    obtain ⟨r,s,K,U,e,hU,hI,⟨u,hr,hs,hu⟩,⟨he,hξ,hS⟩,hb⟩ := hf i
    obtain ⟨E,hE,rfl⟩ := Vogan.Data.recover he
    exact ⟨r,s,K,U,u,E,⟨E.datum.lowestWeight,he.2.2.2.2.2.2⟩,hr,hs,hU,hI,hu,hE,
      hE.weight_eq,hξ.1,hS,hb⟩
  choose r s K U u E ξ hr hs hU hI hu hE hw hξ hS hb using factor
  let F : Factors P := ⟨r,s,K,u,hr,hs⟩
  obtain ⟨T,hT,hX⟩ := Factors.select (F := F) (E := E) (T := U) (ξ := ξ)
    ht hi hA ho hE hb hg hu hU hI hw hξ hS
  obtain ⟨e⟩ := he
  exact ⟨T.val,T.property.1,T.property.2,hT,subquotient_of_iso e.symm hX⟩

/-- A partition of the multiset gives an ordered refinement with precisely
the same normalized characters, split exponents, and lowest types. -/
theorem External.consecutiveInduction {I : Columns} {P : Parabolic G I}
    {Z : Representations.{0} P.pair} (ht : P.ThetaStable)
    (hc : Z.IsHarishChandra) (hi : Z.IsIrreducible)
    (F : Fin I.length → Blocks) (hd : D.Valid p q) (hu : ∑ i, F i = D)
    (ho : ∀ i j, i < j → (F i).earlier (F j)) (hg : ∀ i j, i < j → (F i).Above (F j))
    (hf : ∀ i, ∃ B, D.Restricts (F i) B ∧ Factor P Z i B)
    (he : Nonempty (X ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket P.N.degree).obj Z)) :
    ∃ T : Representations.{0} G.pair, T.IsHarishChandra ∧ T.IsIrreducible ∧
      D.Labels G T ∧ T.IsSubquotient X := by
  obtain ⟨d,hv,rfl⟩ := hd.ordered
  obtain ⟨t,h₁,h₂⟩ := Blocks.consecutive hv F hu ho
  have hsep : ∀ j k, t j < t k → ∀ x ∈ (d.block j).signedCoordinateList,
      ∀ y ∈ (d.block k).signedCoordinateList, y < x :=
    fun j k hjk ↦ hg _ _ hjk _ ((h₂ j _).mp rfl) _ ((h₂ k _).mp rfl)
  have H (i : Fin I.length) :
      ∃ (a b : ℕ) (K : UnitaryPair a b) (T : Representations.{0} K.pair)
        (e : UnitaryBlockDatum a b), T.IsHarishChandra ∧ T.IsIrreducible ∧
          Contains P Z i K T ∧ Designated e K T ∧ Inner d t i e := by
    obtain ⟨B,hb,a,b,K,U,hu',hI,hB,hU⟩ := hf i
    obtain ⟨e,hE,rfl⟩ := labels_iff.mp hB
    refine ⟨a,b,K,U,e,hu',hI,hU,hE,hb.inner hv hE.choose (fun k ↦ h₂ k i) ?_⟩
    intro b h
    rw [← hu]
    exact Multiset.mem_sum.mpr ⟨i,mem_univ _,h⟩
  have hs : Sizes d I t := by
    intro u i
    obtain ⟨a,b,K,U,e,_,_,⟨_,_,hr,hs,_⟩,hE,hI⟩ := H i
    exact hI.sizes hE.choose hr hs u
  obtain ⟨T,hc',hi',hT,hx⟩ := External.inductionOfConstituents ht hc hi hv t h₁ hsep (by
    intro i
    obtain ⟨a,b,K,U,e,hc',hi',hu,hE,hI⟩ := H i
    exact ⟨a,b,K,U,e,hc',hi',hu.tensor hi hc' hi' hE.choose_spec.1.1,
      hE,hI.bottom hv hE.choose h₁ hs⟩) he
  exact ⟨T,hc',hi',labels_iff.mpr ⟨d,hT,rfl⟩,hx⟩

end Upq.Aq
end
