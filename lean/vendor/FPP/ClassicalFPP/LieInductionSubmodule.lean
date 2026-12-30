import ClassicalFPP.PairSubquotients
import ClassicalFPP.LieRestrictionInduction
import ClassicalFPP.LieInductionQuotient
noncomputable section

open CategoryTheory ClassicalFPP.Representations TauCeti.Comodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.RationalInduction

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type u} [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [R : P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (Z : Representations.{u} Q) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)

local notation "U" => UniversalEnvelopingAlgebra ℂ g

local notation "Ind" => pairModule H P Q Z hP hi hinc hder



/-- An equivalence onto a Lie-stable submodule respects the joint action
if its composite with the spanning projection is colinear. -/
theorem isoOfGenerators (X : Representations.{u} P) (S : X.StableSubmodule)
    (d : TauCeti.Comodule ℂ B Z.V) (hd : Z.coaction = d)
    (E : compactLieInducedModule H Z.action ≃ₗ[ℂ] S.asGK.V)
    (hEact : ∀ (x : g) y, E (UniversalEnvelopingAlgebra.ι ℂ x • y) = S.asGK.action x (E y))
    (G : letI := EnvelopingCoaction.comodule P.adjoint hP
         letI := d
         letI := tensor ℂ B U Z.V
         letI := X.coaction
         Hom ℂ B (U ⊗[ℂ] Z.V) X.V)
    (hgen : ∀ (a : U) (v : Z.V),
      S.inclusion (E (a • compactLieInducedGenerator H Z.action v)) =
        (letI := EnvelopingCoaction.comodule P.adjoint hP
         letI := d
         letI := tensor ℂ B U Z.V
         letI := X.coaction
         G (a ⊗ₜ[ℂ] v))) :
    ∃ e : (Ind) ≅ S.asGK, linearMap e.hom = E.toLinearMap := by
  let C := Ind
  letI := EnvelopingCoaction.comodule P.adjoint hP
  letI := d
  letI := tensor ℂ B U Z.V
  letI := X.coaction
  letI := C.coaction
  let q : Hom ℂ B (U ⊗[ℂ] Z.V) C.V :=
    ⟨(compactLieInductionRelations H Z.action).mkQ.restrictScalars ℂ,
     projection_colinear_of_coaction H P Q Z hP hi hinc hder d hd⟩
  let i := S.inclusion
  let T : C.V →ₗ[ℂ] X.V := i.comp E.toLinearMap
  have hT : T.comp q.toLinearMap = G.toLinearMap := by
    apply TensorProduct.ext'
    intro a v
    let N := compactLieInductionRelations H Z.action
    have e : q (a ⊗ₜ[ℂ] v) = a • compactLieInducedGenerator H Z.action v := by
      change N.mkQ (a ⊗ₜ[ℂ] v) = a • N.mkQ (1 ⊗ₜ[ℂ] v)
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change i (E (q (a ⊗ₜ[ℂ] v))) = G (a ⊗ₜ[ℂ] v)
    rw [e]
    exact hgen a v
  have hcol : T.rTensor B ∘ₗ C.coact = X.coact ∘ₗ T := by
    apply LinearMap.ext
    intro w
    have hsurj : Function.Surjective q := (compactLieInductionRelations H Z.action).mkQ_surjective
    obtain ⟨t, rfl⟩ := hsurj w
    change T.rTensor B (C.coact (q t)) = X.coact (T (q t))
    rw [← q.map_coact_apply]
    change T.rTensor B (q.toLinearMap.rTensor B (coact (C := B) t)) = _
    rw [← LinearMap.rTensor_comp_apply, hT]
    exact (G.map_coact_apply t).trans (congrArg X.coact (LinearMap.congr_fun hT t).symm)
  have hi : Function.Injective (i.rTensor B) :=
    Module.Flat.rTensor_preserves_injective_linearMap i Subtype.val_injective
  have hinter : C.Intertwines S.asGK E.toLinearMap := by
    refine ⟨hEact, ?_⟩
    apply LinearMap.ext
    intro w
    apply hi
    change i.rTensor B (S.asGK.coact (E w)) =
      i.rTensor B (E.toLinearMap.rTensor B (C.coact w))
    erw [← LinearMap.rTensor_comp_apply]
    have hiE := LinearMap.congr_fun S.inclusion_intertwines.2 (E w)
    exact hiE.symm.trans (LinearMap.congr_fun hcol w).symm
  exact ⟨isoOfBijective (ofMap E.toLinearMap hinter) E.bijective, rfl⟩

end ClassicalFPP.RationalInduction
