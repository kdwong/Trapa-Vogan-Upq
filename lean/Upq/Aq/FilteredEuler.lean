import ClassicalFPP.SectionTenAdditive
import Upq.Aq.EulerAdditive
import Upq.Aq.CoinductionTensor

/-! # Euler characteristics of modules with the same composition factors -/

noncomputable section
open ClassicalFPP CategoryTheory Finset ClassicalFPP.Representations
open scoped Classical
namespace Upq.Aq.Pf
variable {p q : ℕ} {G : UnitaryPair p q}
  {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {K : GKCoordinates B l} [K.Presentation]

abbrev IrreducibleHC (K : GKCoordinates B l) [K.Presentation] :=
  {X : Representations.{0} K // X.IsHarishChandra ∧ X.IsIrreducible}

/-- The successive quotients may be identified with specified representatives.
The resulting multiset forgets the order of the filtration. -/
inductive Composition (K : GKCoordinates B l) [K.Presentation] :
    Representations.{0} K → Multiset (IrreducibleHC K) → Prop
  | nil {X : Representations.{0} K} : Subsingleton X.V → Composition K X 0
  | cons {X Y : Representations.{0} K} {M : Multiset (IrreducibleHC K)}
      (U : IrreducibleHC K) (i : Y ⟶ X) (f : X ⟶ U.val)
      (ha : Function.Injective (linearMap i)) (hb : Function.Surjective (linearMap f))
      (he : LinearMap.range (linearMap i) = LinearMap.ker (linearMap f))
      (h : Composition K Y M) : Composition K X (U ::ₘ M)

variable (N : SectionFour.RelativeNormalizedInductionData G.pair K)
  {X Y Z : Representations.{0} K} {d : ℕ} {A C : Virtual G}

abbrev rightCohomology (X : Representations.{0} K) (j : ℕ) :=
  (N.rightInductionFunctor G.algebraic.preservesBracket j).obj X

set_option maxHeartbeats 750000 in
theorem induction_exact (i : Y ⟶ X) (f : X ⟶ Z)
    (hi : Function.Injective (linearMap i)) (hf : Function.Surjective (linearMap f))
    (he : LinearMap.range (linearMap i) = LinearMap.ker (linearMap f))
    (ha : EulerClass G (rightCohomology N Y) d A) (hc : EulerClass G (rightCohomology N Z) d C) :
    EulerClass G (rightCohomology N X) d (A + C) := by
  let F := N.normalizedInflationFunctor
  let S := ShortComplex.mk (F.map i) (F.map f) (by
    apply hom_ext
    rw [linearMap_comp,linearMap_zero,← LinearMap.range_le_ker_iff]
    exact he.le)
  have hs : S.ShortExact := {
    exact := (shortComplex_exact_iff_range S).mpr he
    mono_f := mono_of_injective _ hi
    epi_g := epi_of_surjective _ hf }
  let _ := enoughInjectives N.ambient_bracket
  exact EulerClass.extension (G := G) (d := d) (S := S.map (Parabolic.relativeCoinduction N))
    (zuckermanFunctor (Q := N.ambientPair) G.algebraic.preservesBracket
    N.compact.coordinate.toCoalgHom.toLinearMap) (Parabolic.coinduce_exact G N hs) ha hc

theorem Composition.euler {M : Multiset (IrreducibleHC K)}
    (h : Composition K X M) (W : IrreducibleHC K → Virtual G)
    (ha : ∀ V, EulerClass G (rightCohomology N V.val) d (W V)) :
    EulerClass G (rightCohomology N X) d (M.map W).sum := by
  induction h with
  | @nil X hx =>
    have hz (j : ℕ) : Subsingleton (rightCohomology N X j).V := by
      let F := N.rightInductionFunctor G.algebraic.preservesBracket j
      have : F.Additive := by
        let _ := enoughInjectives N.ambient_bracket
        have : (zuckermanDerived (Q := N.ambientPair) G.algebraic.preservesBracket N.ambient_bracket
            N.compact.coordinate.toCoalgHom.toLinearMap j).Additive := SectionTen.derived_additive _ _
        unfold F SectionFour.RelativeNormalizedInductionData.rightInductionFunctor
        infer_instance
      exact (zero_iff _).mp (F.map_isZero ((zero_iff _).mpr hx))
    refine ⟨d,le_rfl,fun _ ↦ 0,fun j ↦ .nil (hz j),fun j _ ↦ hz j,?_⟩
    simp
  | cons U i f hi hf he h ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,add_comm]
    exact induction_exact N i f hi hf he ih (ha U)

end Upq.Aq.Pf
end
