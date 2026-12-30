import ClassicalFPP.FiniteCoefficientHopf
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Localization.FractionRing

noncomputable section

open Algebra Langlands.AlgebraicGeometry
open scoped TensorProduct IntermediateField.algebraAdjoinAdjoin

namespace ClassicalFPP.RationalComodule

/-- Every extension of fields of characteristic zero is formally smooth;
no finite-generation hypothesis is required. -/
theorem formallySmooth_charZero_field (K E : Type*) [Field K] [CharZero K]
    [Field E] [Algebra K E] : FormallySmooth K E := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K E
  letI : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range ((↑) : s → E))) E := hs.isAlgebraic
  letI : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range ((↑) : s → E))) E :=
    Algebra.IsAlgebraic.extendScalars
      (FaithfulSMul.algebraMap_injective (Algebra.adjoin K (Set.range ((↑) : s → E)))
        (IntermediateField.adjoin K (Set.range ((↑) : s → E))))
  exact FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

/-- Formal smoothness of the last algebra makes the first absolute-differential
comparison injective in the Jacobi--Zariski sequence. -/
theorem kaehler_mapBaseChange_injective_of_formallySmooth
    (K A E : Type*) [CommRing K] [CommRing A] [CommRing E]
    [Algebra K A] [Algebra K E] [Algebra A E] [IsScalarTower K A E]
    [FormallySmooth A E] : Function.Injective (KaehlerDifferential.mapBaseChange K A E) := by
  apply (injective_iff_map_eq_zero _).2
  intro ω hω
  obtain ⟨η, rfl⟩ := (H1Cotangent.exact_δ_mapBaseChange K A E ω).mp hω
  rw [Subsingleton.elim η 0, map_zero]

/-- A field containing a domain of characteristic zero is formally smooth over that
domain, through its field of fractions. -/
theorem formallySmooth_field_of_faithful (A E : Type*) [CommRing A] [IsDomain A]
    [CharZero A] [Field E] [Algebra A E] [FaithfulSMul A E] : FormallySmooth A E := by
  letI : Algebra (FractionRing A) E := FractionRing.liftAlgebra A E
  letI : IsScalarTower A (FractionRing A) E := FractionRing.isScalarTower_liftAlgebra A E
  letI : FormallySmooth A (FractionRing A) := FormallySmooth.of_isLocalization (nonZeroDivisors A)
  letI : FormallySmooth (FractionRing A) E := formallySmooth_charZero_field _ _
  exact FormallySmooth.comp A (FractionRing A) E

variable {K A B : Type*} [Field K] [CharZero K] [CommRing A] [CommRing B]
  [HopfAlgebra K A] [HopfAlgebra K B] [IsDomain A] [IsDomain B]
  [Algebra A B] [IsScalarTower K A B]

set_option backward.isDefEq.respectTransparency false in
/-- An injective Hopf morphism between domains in characteristic zero induces an
injective map on the cotangent spaces at their identities. -/
theorem hopfAugmentationCotangentMap_injective
    (f : A →ₐc[K] B) (hf : ∀ a, algebraMap A B a = f a) (hinj : Function.Injective f) :
    Function.Injective (hopfAugmentationCotangentMap K A f) := by
  let E := FractionRing B
  letI : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr
    (fun a b h ↦ hinj ((hf a).symm.trans (h.trans (hf b))))
  letI : FaithfulSMul A E := (faithfulSMul_iff_algebraMap_injective A E).mpr (by
    rw [IsScalarTower.algebraMap_eq A B E]
    exact (IsFractionRing.injective B E).comp (FaithfulSMul.algebraMap_injective A B))
  letI : CharZero A := Algebra.charZero_of_charZero K A
  letI : FormallySmooth A E := formallySmooth_field_of_faithful A E
  have hi := kaehler_mapBaseChange_injective_of_formallySmooth K A E
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  let ω := (hopfCotangentEquiv K A).symm ((1 : A) ⊗ₜ[K] x)
  have hω : KaehlerDifferential.map K K A B ω = 0 := by
    apply (hopfCotangentEquiv K B).injective
    rw [map_zero, hopfCotangentEquiv_map K A f hf]
    simp [ω, hx]
  have hωE : KaehlerDifferential.mapBaseChange K A E ((1 : E) ⊗ₜ[A] ω) = 0 := by
    rw [KaehlerDifferential.mapBaseChange_tmul, one_smul]
    have hcomp : (KaehlerDifferential.map K K B E).restrictScalars A ∘ₗ
        KaehlerDifferential.map K K A B = KaehlerDifferential.map K K A E := by
      apply Derivation.liftKaehlerDifferential_unique
      ext a
      change KaehlerDifferential.map K K B E
        (KaehlerDifferential.map K K A B (KaehlerDifferential.D K A a)) =
          KaehlerDifferential.map K K A E (KaehlerDifferential.D K A a)
      rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D, KaehlerDifferential.map_D,
        IsScalarTower.algebraMap_apply A B E]
    have hmap := congrArg (KaehlerDifferential.map K K B E) hω
    exact (LinearMap.congr_fun hcomp ω).symm.trans (hmap.trans (map_zero _))
  have hz : (1 : E) ⊗ₜ[A] ω = 0 := hi (hωE.trans (map_zero _).symm)
  let e := (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl E E)
    (hopfCotangentEquiv K A)).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange K A E E
      (hopfAugmentationIdeal K A).Cotangent)
  have hxE : (1 : E) ⊗ₜ[K] x = 0 := by
    have h := congrArg e hz
    simpa [e, ω] using h
  exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff K
    (hopfAugmentationIdeal K A).Cotangent (A := E) x).mp hxE

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.RationalComodule

open Langlands.LinearAlgebraicGroups

variable {A B : Type*} [CommRing A] [CommRing B] [HopfAlgebra ℂ A] [HopfAlgebra ℂ B]

/-- Restriction of the original tangent functional along a Hopf morphism, expressed
through the existing identity-cotangent duality. -/
def hopfTangentRestriction (f : A →ₐc[ℂ] B) :
    AlgebraicGroupLieAlgebra ℂ B →ₗ[ℂ] AlgebraicGroupLieAlgebra ℂ A :=
  (tangentCotangentEquiv (B := A)).symm.toLinearMap.comp
    ((hopfAugmentationCotangentMap ℂ A f).dualMap.comp
      (tangentCotangentEquiv (B := B)).toLinearMap)

/-- The restriction evaluates literally as the original tangent functional on the
image of the original coordinate element. -/
theorem hopfTangentRestriction_apply (f : A →ₐc[ℂ] B)
    (D : AlgebraicGroupLieAlgebra ℂ B) (a : A) :
    tangentFunctional A (hopfTangentRestriction f D) a = tangentFunctional B D (f a) := by
  rw [← tangentCotangentEquiv_augmentationClass]
  change tangentCotangentEquiv
    ((tangentCotangentEquiv (B := A)).symm
      ((hopfAugmentationCotangentMap ℂ A f).dualMap (tangentCotangentEquiv D)))
        (hopfAugmentationClass ℂ A a) = _
  rw [LinearEquiv.apply_symm_apply]
  change tangentCotangentEquiv D
    (hopfAugmentationCotangentMap ℂ A f (hopfAugmentationClass ℂ A a)) = _
  rw [hopfAugmentationCotangentMap_class, tangentCotangentEquiv_augmentationClass]

private theorem invariantDerivation_component {H : Type*} [CommRing H] [HopfAlgebra ℂ H]
    (D : AlgebraicGroupLieAlgebra ℂ H) (a : H) :
    LinearMap.tensorComponent (tangentFunctional H D) (Coalgebra.comul a) = D.val a :=
  congrArg (fun E : Derivation ℂ H H ↦ E a)
    (extend_evaluateDerivationAtIdentity ℂ H D.val D.property)

/-- The original invariant derivations intertwine under the Hopf inclusion. -/
theorem hopfTangentRestriction_derivation (f : A →ₐc[ℂ] B)
    (D : AlgebraicGroupLieAlgebra ℂ B) (a : A) :
    f ((hopfTangentRestriction f D).val a) = D.val (f a) := by
  rw [← invariantDerivation_component, ← invariantDerivation_component,
    ← CoalgHomClass.map_comp_comul_apply f a]
  induction Coalgebra.comul (R := ℂ) a using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp only [TensorProduct.map_tmul, LinearMap.tensorComponent_tmul, map_smul,
      hopfTangentRestriction_apply]
    rfl

/-- An injective morphism of complex coordinate Hopf domains is surjective on the
original tangent Lie algebras. -/
theorem hopfTangentRestriction_surjective [IsDomain A] [IsDomain B]
    (f : A →ₐc[ℂ] B) (hinj : Function.Injective f) :
    Function.Surjective (hopfTangentRestriction f) := by
  letI : Algebra A B := f.toAlgHom.toRingHom.toAlgebra
  letI : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq' f.toAlgHom.comp_algebraMap.symm
  have hi := hopfAugmentationCotangentMap_injective f (fun _ ↦ rfl) hinj
  intro D
  obtain ⟨φ, hφ⟩ := LinearMap.dualMap_surjective_of_injective hi (tangentCotangentEquiv D)
  refine ⟨(tangentCotangentEquiv (B := B)).symm φ, ?_⟩
  apply (tangentCotangentEquiv (B := A)).injective
  change tangentCotangentEquiv
    ((tangentCotangentEquiv (B := A)).symm
      ((hopfAugmentationCotangentMap ℂ A f).dualMap
        (tangentCotangentEquiv ((tangentCotangentEquiv (B := B)).symm φ)))) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hφ]

/-- For the original connected point-separated coordinate algebra, its actual finite
coefficient inclusion is surjective on the original tangent Lie algebras. -/
theorem coefficientHopfTangentRestriction_surjective
    {V : Type*} [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ V) (hB : AlgebraicPointsSeparate B)
    (hconn : ∀ e : B, e * e = e → e = 0 ∨ e = 1) :
    Function.Surjective (hopfTangentRestriction (coefficientHopfInclusion (B := B) b)) := by
  letI : IsDomain B := isDomain_of_connected_algebraicPointsSeparate hB hconn
  letI : IsDomain (coefficientHopfAlgebra (B := B) b) := coefficientHopfAlgebra_isDomain b hconn
  exact hopfTangentRestriction_surjective _ (coefficientHopfInclusion_injective b)

end ClassicalFPP.RationalComodule
