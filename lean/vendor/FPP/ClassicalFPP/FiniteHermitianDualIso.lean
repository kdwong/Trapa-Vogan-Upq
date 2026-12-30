import ClassicalFPP.BernsteinFiniteHermitianEvaluation
import ClassicalFPP.HermitianFormRestriction
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open scoped ComplexConjugate

namespace ClassicalFPP.Representations

universe u
variable {C g : Type u} [CommRing C] [HopfAlgebra ℂ C]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates C g} [P.Presentation]
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]
  (γ : PairConjugation P) (hC : AlgebraicPointsSeparate C)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "D" => restrictedHermitianDual T γ hC hP

/-- Finite-dimensional rational Hermitian duality preserves complex dimension. -/
theorem restrictedHermitianDual_finrank :
    Module.finrank ℂ (D).V = Module.finrank ℂ T.V := by
  let e := ConjugateSpace.of T.V
  letI : FiniteDimensional ℂ (conjugateModule T γ hC).V :=
    Module.Finite.of_surjective e.toLinearMap e.surjective
  have hbij : Function.Bijective (starRingEnd ℂ) := by
    constructor
    · intro a b h
      simpa only [starRingEnd_self_apply] using congrArg (starRingEnd ℂ) h
    · intro a
      exact ⟨conj a, starRingEnd_self_apply a⟩
  have hc : Module.finrank ℂ T.V = Module.finrank ℂ (conjugateModule T γ hC).V :=
    congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (starRingEnd ℂ) e.toAddEquiv hbij
      (fun a v ↦ e.map_smul' a v))
  exact (restrictedDualFiniteEquiv (conjugateModule T γ hC).coaction hC).finrank_eq.trans
    ((Subspace.dual_finrank_eq (K := ℂ) (V := (conjugateModule T γ hC).V)).trans hc.symm)

/-- The ACTUAL dual morphism of a nondegenerate invariant form is an
isomorphism on a finite-dimensional algebraic joint module. -/
def finiteInvariantHermitianDualIso (H : T.InvariantHermitianForm γ)
    (hH : H.toForm.Nondegenerate) : T ≅ (D) := by
  letI := restrictedHermitianDual_finiteDimensional γ hC hP T
  let f := H.toDualMorphism hC hP
  have hinj : Function.Injective (linearMap f) :=
    formToRestrictedHermitianDual_injective T γ hC hP H.toForm
      H.lieInvariant H.compactInvariant hH
  have hsurj : Function.Surjective (linearMap f) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (restrictedHermitianDual_finrank T γ hC hP).symm).mp hinj
  exact isoOfBijective f ⟨hinj, hsurj⟩

/-- The inverse is normalized by the original invariant form, not by an
independent identification of the finite type with its dual. -/
theorem finiteInvariantHermitianDualIso_inv_evaluation
    (H : T.InvariantHermitianForm γ) (hH : H.toForm.Nondegenerate)
    (z : (D).V) (v : T.V) :
    H.toForm v (linearMap (finiteInvariantHermitianDualIso T γ hC hP H hH).inv z) =
      restrictedHermitianEvaluation T γ hC hP z v := by
  let e := finiteInvariantHermitianDualIso T γ hC hP H hH
  have he : e.hom = H.toDualMorphism hC hP := rfl
  have h := congrArg (fun k ↦ restrictedHermitianEvaluation T γ hC hP (linearMap k z) v)
    e.inv_hom_id
  simpa only [linearMap_comp, LinearMap.comp_apply, linearMap_id, LinearMap.id_apply,
    he, InvariantHermitianForm.toDualMorphism_evaluation] using h

end ClassicalFPP.Representations
