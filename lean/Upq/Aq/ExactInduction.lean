import Upq.Aq.DerivedMono
import Upq.Aq.FilteredEuler
import Upq.Aq.Refinement
import SharedGK.Subquotients.Subobjects

/-! # Induction of a subquotient when the adjacent degrees vanish -/

noncomputable section
open ClassicalFPP CategoryTheory CategoryTheory.Limits ClassicalFPP.Representations
open scoped Classical
namespace Upq.Aq.Parabolic
variable {p q : ℕ} {I : Columns} {G : UnitaryPair p q} (P : Parabolic G I)
  {W Z : Representations.{0} P.pair}

abbrev induce := P.N.rightInductionFunctor G.algebraic.preservesBracket P.N.degree

set_option maxHeartbeats 800000 in
theorem exact_maps {U V T : Representations.{0} P.pair} (i : U ⟶ V) (f : V ⟶ T)
    (hi : Function.Injective (linearMap i)) (hf : Function.Surjective (linearMap f))
    (he : LinearMap.range (linearMap i) = LinearMap.ker (linearMap f)) :
    (Concentrated P T → Function.Injective (linearMap (P.induce.map i))) ∧
    (Concentrated P U → Function.Surjective (linearMap (P.induce.map f))) := by
  let F := P.N.normalizedInflationFunctor
  let S := ShortComplex.mk (F.map i) (F.map f) (by
    apply hom_ext
    rw [linearMap_comp,linearMap_zero,← LinearMap.range_le_ker_iff]
    exact he.le)
  have hs : S.ShortExact := {
    exact := (shortComplex_exact_iff_range S).mpr he
    mono_f := mono_of_injective _ hi
    epi_g := epi_of_surjective _ hf }
  let R := S.map (relativeCoinduction P.N)
  have hr : R.ShortExact := coinduce_exact G P.N hs
  let _ := enoughInjectives P.N.ambient_bracket
  let _ := HasDerivedCategory.standard (Representations.{0} P.N.ambientPair)
  let _ := HasDerivedCategory.standard (Representations.{0} G.pair)
  let J := zuckermanFunctor (Q := P.N.ambientPair) G.algebraic.preservesBracket
    P.N.compact.coordinate.toCoalgHom.toLinearMap
  constructor
  · intro hz
    have := Pf.derived_mono J R hr P.N.degree fun j hj ↦
      (zero_iff _).mpr (hz j (by omega))
    exact injective_of_mono ((J.rightDerived P.N.degree).map R.f)
  intro hz
  have := RightDerived.rightDerived_epi_on_shortExact J R hr P.N.degree
    ((zero_iff _).mpr (hz _ (Nat.succ_ne_self _)))
  exact surjective_of_epi ((J.rightDerived P.N.degree).map R.g)

/-- The cokernel of the inclusion and the kernel of the quotient
are subquotients of the original inducing module. -/
theorem subquotient (h : Z.IsSubquotient W)
    (hv : ∀ U : Representations.{0} P.pair, U.IsSubquotient W → Concentrated P U) :
    (P.induce.obj Z).IsSubquotient (P.induce.obj W) := by
  obtain ⟨M,i,f,hi,hf⟩ := h
  have hc : (linearImage i).quotientGK.IsSubquotient W :=
    ⟨W,𝟙 _,cokernelProjection i,Function.injective_id,cokernelProjection_surjective i⟩
  have hk : (linearKernel f).asGK.IsSubquotient W :=
    ⟨_,kernelInclusion f ≫ i,𝟙 _,hi.comp (kernelInclusion_injective f),Function.surjective_id⟩
  exact ⟨P.induce.obj M,P.induce.map i,P.induce.map f,
    (P.exact_maps i (cokernelProjection i) hi (cokernelProjection_surjective i)
      (ker_cokernelProjection i).symm).1 (hv _ hc),
    (P.exact_maps (kernelInclusion f) f (kernelInclusion_injective f) hf
      (range_kernelInclusion f)).2 (hv _ hk)⟩

end Upq.Aq.Parabolic
end
