import SharedGK.Modules.Extension
import ClassicalFPP.LieInductionCompactBaseChange
import ClassicalFPP.SectionFourPairCoordinateTransport

/-! Replace an injective Lie map of pairs by the inclusion of its range. -/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory LieAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.Representations

namespace ClassicalFPP.RationalInduction

universe u

variable {A B g h : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (j : h →ₗ⁅ℂ⁆ g) (hj : Function.Injective j)

local notation "H" => j.range
local notation "e" => LieEquiv.ofInjective j hj

/-- The same pair written on the range of its Lie inclusion. -/
def lieRangePair (S : GKCoordinates A h) : GKCoordinates A H where
  inclusion := (e).toLieHom.comp S.inclusion
  adjoint := transport S.adjoint (e).symm.toLinearEquiv

/-- The image of an injective Lie map has the same algebraic compact group. -/
instance lieRangePresentation (S : GKCoordinates A h) [R : S.Presentation] :
    (lieRangePair j hj S).Presentation := by
  letI := R.pair.finite
  letI : FiniteDimensional ℂ H := Module.Finite.equiv (e).toLinearEquiv
  letI := S.adjoint
  letI := (lieRangePair j hj S).adjoint
  have hc := (transportHom S.adjoint (e).symm.toLinearEquiv).map_coact
  have ht : ((e).toLieHom.toLinearMap.rTensor A).comp S.adjoint.coact =
      (lieRangePair j hj S).adjoint.coact.comp (e).toLieHom.toLinearMap := by
    apply LinearMap.ext
    intro x
    change _ = ((e).symm.toLinearEquiv.rTensor A).symm (S.adjoint.coact ((e).symm ((e) x)))
    rw [LieEquiv.symm_apply_apply]
    rfl
  refine R.extendLie _ ((e).injective.comp R.injective)
    (EnvelopingCoaction.preservesBracket_of_injective _ _ R.preservesBracket
      (e).symm.toLieHom (e).symm.injective hc) ?_ (e).toLieHom rfl ht
  intro D x
  obtain ⟨y, rfl⟩ := (e).surjective x
  have he : (lieRangePair j hj S).adjoint.coact ((e) y) =
      TensorProduct.map (e).toLinearEquiv.toLinearMap (LinearMap.id : A →ₗ[ℂ] A)
        (S.adjoint.coact y) := (LinearMap.congr_fun ht y).symm
  change LinearMap.tensorComponent (tangentFunctional A D)
    ((lieRangePair j hj S).adjoint.coact ((e) y)) = ⁅(e) (S.inclusion D), (e) y⁆
  rw [he, LinearMap.tensorComponent_map, LinearMap.comp_id, ← LieEquiv.map_lie]
  exact congrArg (e) (R.adjoint_differential D y)

private theorem range_incl_eq (x : H) : (H).incl x = j ((e).symm x) := by
  have he := congrArg Subtype.val ((e).apply_symm_apply x)
  exact he.symm

variable {P : GKCoordinates A g} [P.Presentation] {P₀ : GKCoordinates A h} [P₀.Presentation]

theorem lieRangePair_inclusion (hi : j.comp P₀.inclusion = P.inclusion) :
    (H).incl.comp (lieRangePair j hj P₀).inclusion = P.inclusion := by
  apply LieHom.ext
  intro D
  exact DFunLike.congr_fun hi D

theorem lieRangePair_adjoint
    (ha : (j.toLinearMap.rTensor A).comp P₀.adjoint.coact = P.adjoint.coact.comp j.toLinearMap) :
    ((H).incl.toLinearMap.rTensor A).comp (lieRangePair j hj P₀).adjoint.coact =
      P.adjoint.coact.comp (H).incl.toLinearMap := by
  letI := P₀.adjoint
  letI := P.adjoint
  letI := (lieRangePair j hj P₀).adjoint
  let E := transportHom P₀.adjoint (e).symm.toLinearEquiv
  let J : TauCeti.Comodule.Hom ℂ A h g := ⟨j.toLinearMap, ha⟩
  have hf : (J.comp E).toLinearMap = (H).incl.toLinearMap := by
    ext x
    exact (range_incl_eq j hj x).symm
  simpa only [hf, LinearMap.rTensor_def] using (J.comp E).map_coact

/-- An equivalence on joint modules over the original coordinate algebra. -/
def lieRangePairEquivalence (P₀ : GKCoordinates A h) [P₀.Presentation] (hA : AlgebraicPointsSeparate A) :
    Representations.{u} (lieRangePair j hj P₀) ≌ Representations.{u} P₀ := by
  apply SectionFour.pairCoordinateEquivalenceOfIso _ _ hA (BialgEquiv.refl ℂ A) (e)
  · intro D
    change e (P₀.inclusion D) = e (P₀.inclusion (coordinateTangentMap (BialgHom.id ℂ A) D))
    rw [coordinateTangentMap_id] <;> rfl
  · intro p x
    letI := P₀.adjoint
    letI := (lieRangePair j hj P₀).adjoint
    have he := atPoint_natural p ((e).symm.toLinearEquiv.toLinearMap)
      (transportHom P₀.adjoint (e).symm.toLinearEquiv).map_coact ((e) x)
    change atPoint p P₀.adjoint ((e).symm ((e) x)) =
      (e).symm (atPoint p (lieRangePair j hj P₀).adjoint ((e) x)) at he
    have hh := congrArg (e) he
    have hp : p.comp (BialgEquiv.refl ℂ A).toAlgEquiv.toAlgHom = p := by
      ext a
      rfl
    rw [hp]
    simpa only [LieEquiv.apply_symm_apply, LieEquiv.symm_apply_apply] using hh

private theorem rangeEquivalence_coaction
    (hA : AlgebraicPointsSeparate A) (V : Representations.{u} P₀) :
    ((lieRangePairEquivalence j hj P₀ hA).inverse.obj V).coaction =
      corestrictRationalComodule (BialgHom.id ℂ A).toCoalgHom V.coaction :=
  (inferInstance : (lieRangePair j hj P₀).Presentation).action_injective
    (Representations.action_coaction ((lieRangePairEquivalence j hj P₀ hA).inverse.obj V))

set_option maxHeartbeats 540000 in
/-- The two restrictions agree after the identification with the range. -/
def restrictLieRangeObjIso (hi : j.comp P₀.inclusion = P.inclusion)
    (ha : (j.toLinearMap.rTensor A).comp P₀.adjoint.coact = P.adjoint.coact.comp j.toLinearMap)
    (hA : AlgebraicPointsSeparate A) (V : Representations.{u} P) :
    (restrictLieFunctor (H).incl (lieRangePair_inclusion j hj hi) (lieRangePair_adjoint j hj ha)).obj V ≅
      (lieRangePairEquivalence j hj P₀ hA).inverse.obj ((restrictLieFunctor j hi ha).obj V) := by
  refine isoOfLinearEquiv (LinearEquiv.refl ℂ V.V) ⟨?_, ?_⟩
  · intro x v
    change V.action ((H).incl x) v = V.action (j ((e).symm x)) v
    rw [range_incl_eq j hj x]
  · symm
    apply colinear_of_algebraicPoints hA
    intro p v
    let Y := (restrictLieFunctor j hi ha).obj V
    let Z := (restrictLieFunctor (H).incl (lieRangePair_inclusion j hj hi)
      (lieRangePair_adjoint j hj ha)).obj V
    have hY : Y.coaction = V.coaction := inflate_coaction j hi ha V
    have hZ : Z.coaction = V.coaction :=
      inflate_coaction (H).incl (lieRangePair_inclusion j hj hi) (lieRangePair_adjoint j hj ha) V
    change atPoint p Z.coaction v =
      atPoint p ((lieRangePairEquivalence j hj P₀ hA).inverse.obj Y).coaction v
    let a := fun c : TauCeti.Comodule ℂ A V.V ↦ atPoint p c v
    have ht : a (corestrictRationalComodule (BialgHom.id ℂ A).toCoalgHom Y.coaction) =
        a Y.coaction :=
      SectionFour.pairCoordinate_corestrict_atPoint (BialgHom.id ℂ A) Y.coaction p v
    exact (congrArg a hZ).trans ((congrArg a hY).symm.trans
      (ht.symm.trans (congrArg a (rangeEquivalence_coaction j hj (P₀ := P₀) hA Y)).symm))

variable {Q : GKCoordinates B g} [Q.Presentation] {Q₀ : GKCoordinates B h} [Q₀.Presentation]

/-- The same compact restriction after replacing the Lie inclusion by
the inclusion of its range. -/
def lieRangeCompactRestriction (s : GKCoordinates.CompactRestriction P₀ Q₀) :
    GKCoordinates.CompactRestriction (lieRangePair j hj P₀) (lieRangePair j hj Q₀) where
  coordinate := s.coordinate
  tangent := s.tangent
  inclusion_eq := by
    apply LieHom.ext
    intro D
    exact congrArg (e) (DFunLike.congr_fun s.inclusion_eq D)
  tangent_eq := s.tangent_eq
  adjoint_eq := by
    apply LinearMap.ext
    intro x
    apply ((e).symm.toLinearEquiv.rTensor B).injective
    let f := (e).symm.toLinearEquiv.toLinearMap
    letI := P₀.adjoint
    letI := Q₀.adjoint
    letI := (lieRangePair j hj P₀).adjoint
    letI := (lieRangePair j hj Q₀).adjoint
    have hP : f.rTensor A ((lieRangePair j hj P₀).adjoint.coact x) = P₀.adjoint.coact (f x) := by
      have h := LinearMap.congr_fun (transportHom P₀.adjoint (e).symm.toLinearEquiv).map_coact x
      exact h
    have hQ : f.rTensor B ((lieRangePair j hj Q₀).adjoint.coact x) = Q₀.adjoint.coact (f x) := by
      have h := LinearMap.congr_fun (transportHom Q₀.adjoint (e).symm.toLinearEquiv).map_coact x
      exact h
    change f.rTensor B ((lieRangePair j hj Q₀).adjoint.coact x) =
      f.rTensor B (s.coordinate.toCoalgHom.toLinearMap.lTensor H
        ((lieRangePair j hj P₀).adjoint.coact x))
    have hc : (f.rTensor B).comp (s.coordinate.toCoalgHom.toLinearMap.lTensor H) =
        (s.coordinate.toCoalgHom.toLinearMap.lTensor h).comp (f.rTensor A) := by
      apply TensorProduct.ext'
      intro z a
      rfl
    have hc' := LinearMap.congr_fun hc ((lieRangePair j hj P₀).adjoint.coact x)
    simp only [LinearMap.comp_apply] at hc'
    rw [hQ, hc', hP]
    exact LinearMap.congr_fun s.adjoint_eq ((e).symm x)

end ClassicalFPP.RationalInduction
