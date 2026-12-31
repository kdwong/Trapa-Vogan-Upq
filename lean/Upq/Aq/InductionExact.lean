import Upq.Aq.EulerSum

/-! # Finite length under extensions of inducing modules -/

noncomputable section
open ClassicalFPP CategoryTheory
open scoped Classical
namespace Upq.Aq.Pf
open Representations
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns}

theorem Series.middle {X Y Z : Representations.{0} G.pair} {A C : Virtual G}
    {i : Y ⟶ X} {f : X ⟶ Z} (he : (linearMap i).range = (linearMap f).ker)
    (ha : Series G Y A) (hc : Series G Z C) :
    ∃ B, Series G X B ∧ (Subsingleton Y.V → Subsingleton Z.V → Subsingleton X.V) := by
  let r := kernelInclusion i
  let t := cokernelProjection f
  obtain ⟨_,_,_,hu,_⟩ := (ExactPair.kernel _ (cokernelProjection_surjective r)).cut ha
  obtain ⟨_,_,hv,_,_⟩ := (ExactPair.kernel _ (cokernelProjection_surjective f)).cut hc
  refine ⟨_,Series.segment (range_kernelInclusion i) he (ker_cokernelProjection f).symm hu hv,?_⟩
  intro hy hz
  have hi : Function.Injective (linearMap f) := by
    rw [← LinearMap.ker_eq_bot,← he]
    exact LinearMap.range_eq_bot.mpr (LinearMap.ext fun y ↦ by rw [hy.elim y 0,map_zero]; rfl)
  exact hi.subsingleton

namespace WeylTensor
variable (P : Parabolic G I) {X Y Z : Representations.{0} P.pair}

set_option maxHeartbeats 1100000 in
theorem euler_extension (i : Y ⟶ X) (f : X ⟶ Z)
    (hi : Function.Injective (linearMap i)) (hf : Function.Surjective (linearMap f))
    (he : LinearMap.range (linearMap i) = LinearMap.ker (linearMap f))
    {A C : Virtual G} (ha : HasEuler P Y A) (hc : HasEuler P Z C) : HasEuler P X (A+C) := by
  let F := P.N.normalizedInflationFunctor
  let S := ShortComplex.mk (F.map i) (F.map f) (by
    apply hom_ext
    rw [linearMap_comp,linearMap_zero,← LinearMap.range_le_ker_iff]
    exact he.le)
  have hs : S.ShortExact := {
    exact := (shortComplex_exact_iff_range S).mpr he
    mono_f := mono_of_injective _ hi
    epi_g := epi_of_surjective _ hf }
  let T := S.map P.coinduceQ
  have ht : T.ShortExact := P.coinduceQ_exact hs
  let _ := enoughInjectives P.N.ambient_bracket
  let _ := HasDerivedCategory.standard (Representations.{0} P.N.ambientPair)
  let _ := HasDerivedCategory.standard (Representations.{0} G.pair)
  let D := zuckermanFunctor (Q := P.N.ambientPair) G.algebraic.preservesBracket
    P.N.compact.coordinate.toCoalgHom.toLinearMap
  have hi' := @Representations.injective_of_mono _ _ _ _ _ _ _ _ _ _ _ ht.mono_f
  have hf' := @Representations.surjective_of_epi _ _ _ _ _ _ _ _ _ _ _ ht.epi_g
  suffices ∃ B, HasEuler P X B by
    obtain ⟨B,hB⟩ := this
    have hA := euler_exact P T.f T.g hi' hf' ((shortComplex_exact_iff_range _).mp ht.exact) hB hc
    rwa [EulerClass.unique ha hA,sub_add_cancel]
  obtain ⟨m,hm,U,hU,hu,_⟩ := ha
  obtain ⟨n,hn,V,hV,hv,_⟩ := hc
  have h (j : ℕ) := Series.middle (G := G)
    ((shortComplex_exact_iff_range _).mp (RightDerived.rightDerived_exact_on_shortExact D T ht j))
    (hU j) (hV j)
  choose B hB hb using h
  exact ⟨_,max m n,hm.trans (le_max_left _ _),B,hB,
    fun j hj ↦ hb j (hu j (by omega)) (hv j (by omega)),rfl⟩

end WeylTensor
end Upq.Aq.Pf
end
