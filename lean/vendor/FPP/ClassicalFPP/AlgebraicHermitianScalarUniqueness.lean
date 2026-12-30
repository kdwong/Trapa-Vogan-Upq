import SharedGK.Modules.Basic
import ClassicalFPP.AdmissibleSchur
import ClassicalFPP.PairInvariantHermitianDual
import ClassicalFPP.HermitianFormRestriction
import ClassicalFPP.HermitianComparison
import ClassicalFPP.FiniteHermitianDualIso
import ClassicalFPP.FiniteCompactAverage
import ClassicalFPP.RestrictedDualFiniteSupport
import ClassicalFPP.CompactFiniteMultiplicityCuts
import ClassicalFPP.RegularHomTensor
import ClassicalFPP.PairHeckeEquivariant

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open WithConv
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.Representations

universe u

variable {B g ι : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [DecidableEq ι]
  {P : GKCoordinates B g} [P.Presentation] (X : Representations.{u} P)
  (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)

include hB hP D hD hDfin in
/-- Finite compact multiplicities give the algebraic Schur lemma for an
irreducible algebraic joint module. -/
theorem endomorphism_scalar_of_finiteMultiplicity
    (hX : X.IsIrreducible)
    (hfin : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ B U), letI := c; letI := X.coaction
      Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B U X.V))
    (f : X ⟶ X) :
    ∃ a : ℂ, linearMap f = a • LinearMap.id := by
  refine hX.scalar ?_ f
  rw [← X.action_coaction, GKCoordinates.Presentation.multiplicities_iff]
  intro n c _
  let := X.coaction
  let := c
  let U := ULift.{u} (Fin n → ℂ)
  let e : U ≃ₗ[ℂ] (Fin n → ℂ) := ULift.moduleEquiv
  have : FiniteDimensional ℂ U := Module.Finite.equiv e.symm
  let := transport c e
  have := hfin U (transport c e)
  exact Module.Finite.equiv (homPrecompEquiv (transport c e) c X.coaction hB e
    (transportHom c e).map_coact).symm

end ClassicalFPP.Representations

namespace ClassicalFPP.Representations.InvariantHermitianForm

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]
  (X : Representations.{u} P) (γ : PairConjugation P)
  (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

/-- Algebraic Schur uniqueness gives one real normalization for all vectors of
an invariant Hermitian form. -/
theorem scalar_of_dualIso
    (H G : X.InvariantHermitianForm γ)
    (e : X ≅ restrictedHermitianDual X γ hB hP)
    (he : e.hom = H.toDualMorphism hB hP)
    (hSchur : ∀ f : X ⟶ X, ∃ a : ℂ, linearMap f = a • LinearMap.id)
    (hH : H.toForm ≠ 0) (hG : G.toForm ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ G.toForm = (r : ℂ) • H.toForm := by
  let f := G.toDualMorphism hB hP ≫ e.inv
  obtain ⟨a, ha⟩ := hSchur f
  have hforms : G.toForm = a • H.toForm := by
    ext v w
    have h := LinearMap.congr_fun ha w
    change linearMap e.inv (linearMap (G.toDualMorphism hB hP) w) = a • w at h
    have hk := congrArg (fun z : X.V ↦
      restrictedHermitianEvaluation X γ hB hP (linearMap e.hom z) v) h
    have hi := LinearMap.congr_fun (congrArg linearMap e.inv_hom_id)
      (linearMap (G.toDualMorphism hB hP) w)
    simp only [linearMap_comp, LinearMap.comp_apply, linearMap_id, LinearMap.id_apply] at hi
    rw [hi, G.toDualMorphism_evaluation, map_smul, he] at hk
    simpa only [map_smul, LinearMap.smul_apply,
      H.toDualMorphism_evaluation, LinearMap.smul_apply, smul_eq_mul] using hk
  obtain ⟨r, hr⟩ := scalar_real_of_hermitian H.toForm G.toForm
    H.hermitian G.hermitian hH hforms
  refine ⟨r, ?_, hr ▸ hforms⟩
  intro hz
  apply hG
  rw [hr, hz, Complex.ofReal_zero, zero_smul] at hforms
  exact hforms

end ClassicalFPP.Representations.InvariantHermitianForm

namespace ClassicalFPP.Representations.InvariantHermitianForm

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]
  (T : Representations.{u} P)
  (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

variable {ι : Type u} [DecidableEq ι]
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))

include hDfin h₀ in
/-- A nondegenerate invariant form on an admissible algebraic joint module
identifies the module with its rational Hermitian dual. -/
def dualIso_of_finiteMultiplicity
    (H : T.InvariantHermitianForm γ) (hH : H.toForm.Nondegenerate)
    (hfin : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ B U), letI := c; letI := T.coaction
      Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B U T.V)) :
    T ≅ restrictedHermitianDual T γ hB hP := by
  let Y := conjugateModule T γ hB
  let f := H.toDualMorphism hB hP
  have hi := formToRestrictedHermitianDual_injective T γ hB hP H.toForm
    H.lieInvariant H.compactInvariant hH
  have hsep (y : Y.V)
      (hy : ∀ x : T.V, restrictedDualEvaluation Y.coaction hB (linearMap f x) y = 0) :
      y = 0 := by
    obtain ⟨v, rfl⟩ := (ConjugateSpace.of T.V).surjective y
    have hv := hH.1 v (fun x ↦
      (formToRestrictedHermitianDual_evaluation T γ hB hP H.toForm
        H.lieInvariant H.compactInvariant v x).symm.trans (hy x))
    rw [hv, map_zero]
    rfl
  have hcut (s : Finset ι) : FiniteDimensional ℂ
      (LinearMap.range (CompactHecke.inverseCut D hD Y.coaction s)) :=
    CompactHecke.finite_range_inverseCut_of_finiteMultiplicity D hD hDfin
      Y.coaction hB i₀ h₀
      (fun _ _ _ _ c ↦ by
        dsimp only [Y]
        rw [conjugateModule_coaction]
        exact finite_hom_conjugate_of_finiteMultiplicity γ.coordinate hB T.coaction c hfin) s
  exact isoOfBijective f ⟨hi,
    PairHecke.surjective_restrictedDual_of_separating_finiteSupport
      D hD hDfin hP hB f hsep hcut⟩

include hB hP D hD hDfin i₀ h₀ in
/-- Two invariant Hermitian forms on an irreducible admissible algebraic pair
module differ by one nonzero real scalar. -/
theorem scalar_of_finiteMultiplicity
    (hT : T.IsIrreducible)
    (hfin : ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ B U), letI := c; letI := T.coaction
      Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B U T.V))
    (H G : T.InvariantHermitianForm γ)
    (hH : H.toForm.Nondegenerate) (hG : G.toForm ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ G.toForm = (r : ℂ) • H.toForm := by
  have : Nontrivial T.V := hT.1
  have hHne : H.toForm ≠ 0 := by
    intro hz
    obtain ⟨v, hv⟩ := exists_ne (0 : T.V)
    apply hv
    apply hH.1 v
    intro w
    simp [hz]
  exact scalar_of_dualIso T γ hB hP H G
    (dualIso_of_finiteMultiplicity T γ hB hP D hD hDfin i₀ h₀ H hH hfin) rfl
    (fun f ↦ Representations.endomorphism_scalar_of_finiteMultiplicity
      T hB hP D hD hDfin hT hfin f) hHne hG

include hB hP in
/-- On a finite-dimensional irreducible algebraic joint module, two nonzero
invariant Hermitian forms differ by one nonzero real scalar. -/
theorem finite_scalar
    [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (H G : T.InvariantHermitianForm γ)
    (hH : H.toForm.Nondegenerate) (hG : G.toForm ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ G.toForm = (r : ℂ) • H.toForm := by
  have : Nontrivial T.V := hT.1
  have hHne : H.toForm ≠ 0 := by
    intro hz
    obtain ⟨v, hv⟩ := exists_ne (0 : T.V)
    apply hv
    apply hH.1 v
    intro w
    simp [hz]
  exact scalar_of_dualIso T γ hB hP H G
    (finiteInvariantHermitianDualIso T γ hB hP H hH) rfl
    (fun f ↦ T.finite_endomorphism_scalar hT f) hHne hG

end ClassicalFPP.Representations.InvariantHermitianForm
