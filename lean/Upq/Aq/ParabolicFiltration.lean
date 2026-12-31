import Upq.Aq.RadicalQuotient

/-! # Filtration by normalized parabolic coinductions -/

noncomputable section
open ClassicalFPP CategoryTheory
open ClassicalFPP.Representations
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.WeylTensor
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} (P : Parabolic G I)

/-- A filtration by inflations of finite-dimensional Levi modules with
the determinant normalization. -/
inductive LeviFiltration :
    Representations.{0} P.N.parabolicPair → List (Representations.{0} P.pair) → Prop
  | nil {X : Representations.{0} P.N.parabolicPair} : Subsingleton X.V → LeviFiltration X []
  | step {X Y : Representations.{0} P.N.parabolicPair}
      (hX : FiniteDimensional ℂ X.V) (hY : FiniteDimensional ℂ Y.V) {Z : Representations.{0} P.pair}
      {l} (i : Y ⟶ X) (f : X ⟶ P.N.normalizedInflationFunctor.obj Z)
      (hi : Function.Injective (linearMap i)) (hf : Function.Surjective (linearMap f))
      (he : LinearMap.range (linearMap i) = LinearMap.ker (linearMap f))
      (hz : FiniteDimensional ℂ Z.V) (h : LeviFiltration Y l) :
      LeviFiltration X (Z :: l)

theorem has_levi_filtration (X : Representations.{0} P.N.parabolicPair)
    [FiniteDimensional ℂ X.V] : ∃ l, LeviFiltration P X l := by
  rcases subsingleton_or_nontrivial X.V with h|h
  · exact ⟨[],.nil h⟩
  have hY : FiniteDimensional ℂ (P.radicalPart X).asGK.V :=
    inferInstanceAs (FiniteDimensional ℂ (P.nilSpan X))
  have hz : FiniteDimensional ℂ (P.leviQuotient X).V :=
    inferInstanceAs (FiniteDimensional ℂ (X.V ⧸ P.nilSpan X))
  obtain ⟨l,hl⟩ := has_levi_filtration (P.radicalPart X).asGK
  let i := ofMap (P.radicalPart X).inclusion (P.radicalPart X).inclusion_intertwines
  refine ⟨_,.step (Z := P.leviQuotient X) ‹_› hY i (P.leviProjection X) ?_
    (P.leviProjection_surjective X) ?_ hz hl⟩
  · exact Subtype.val_injective
  · rw [P.leviProjection_kernel]
    exact Submodule.range_subtype _
termination_by Module.finrank ℂ X.V
decreasing_by exact Submodule.finrank_lt (P.nilSpan_ne_top X)

/-- A filtration by normalized coinductions from finite-dimensional Levi
modules. All its arrows are morphisms of the ambient algebraic pair with
the smaller compact group. -/
inductive ParabolicFiltration :
    Representations.{0} P.N.ambientPair → List (Representations.{0} P.pair) → Prop
  | nil {X : Representations.{0} P.N.ambientPair} : Subsingleton X.V → ParabolicFiltration X []
  | step {X Y : Representations.{0} P.N.ambientPair} {Z : Representations.{0} P.pair}
      {l} (i : Y ⟶ X) (f : X ⟶ P.N.normalizedCoinductionFunctor.obj Z)
      (hi : Function.Injective (linearMap i)) (hf : Function.Surjective (linearMap f))
      (he : LinearMap.range (linearMap i) = LinearMap.ker (linearMap f))
      (hz : FiniteDimensional ℂ Z.V) (h : ParabolicFiltration Y l) :
      ParabolicFiltration X (Z :: l)

theorem LeviFiltration.coinduce {X l} (h : LeviFiltration P X l) :
    ParabolicFiltration P (P.coinduceQ.obj X) l := by
  induction h with
  | nil hs =>
    exact .nil ((zero_iff _).mp (P.coinduceQ.map_isZero ((zero_iff _).mpr hs)))
  | @step X Y _ _ Z l i f hi hf he hz _ ih =>
    let S := ShortComplex.mk i f (by
      apply hom_ext
      rw [linearMap_comp,linearMap_zero,← LinearMap.range_le_ker_iff,he])
    have hs : S.ShortExact := {
      exact := (shortComplex_exact_iff_range S).mpr he
      mono_f := mono_of_injective i hi
      epi_g := epi_of_surjective f hf }
    have ht := P.coinduceQ_exact hs
    have hi' := @Representations.injective_of_mono _ _ _ _ _ _ _ _ _ _ _ ht.mono_f
    have hf' := @Representations.surjective_of_epi _ _ _ _ _ _ _ _ _ _ _ ht.epi_g
    exact .step (Z := Z) (S.map P.coinduceQ).f (S.map P.coinduceQ).g
      hi' hf' ((shortComplex_exact_iff_range _).mp ht.exact) hz ih

end Upq.Aq.Pf.WeylTensor
end
