import ClassicalFPP.RelativeCompactFiniteMultiplicity

/-! Compact multiplicity and relative cochains in every degree. -/
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 520000
namespace ClassicalFPP
namespace LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A B k : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing k] [LieAlgebra ℂ k] [FiniteDimensional ℂ k]
  (H : LieSubalgebra ℂ k) {K : GKCoordinates A k} [K.Presentation] {M : GKCoordinates B k} [M.Presentation]
  (J : GKCoordinates B H) [J.Presentation] (hM : EnvelopingCoaction.PreservesBracket M.adjoint)
  (hJad : (H.incl.toLinearMap.rTensor B).comp J.adjoint.coact =
    M.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B) (hJin : H.incl.comp J.inclusion = M.inclusion)
  (hMd : ∀ D x, LinearMap.tensorComponent (tangentFunctional B D) (M.adjoint.coact x) =
    ⁅M.inclusion D, x⁆)
  (hJ : Function.Surjective J.inclusion)

include hJ in
/-- Choosing linear representatives of cohomology classes gives a
linear injection of the derived compact multiplicity space into the
space of equivariant maps on the exterior tensor coefficient. -/
theorem compact_cochain_embedding
    (s : GKCoordinates.CompactRestriction K M)
    (hK : EnvelopingCoaction.PreservesBracket K.adjoint)
    (hKfull : Function.Surjective K.inclusion)
    (hAred : IsLinearlyReductive.{u} A) (hBred : IsLinearlyReductive.{u} B)
    (T : Representations.{u} K) [FiniteDimensional ℂ T.V] (V : Representations.{u} M)
    (n : ℕ) :
    let W := relativeExteriorGKModule H M J hM hJad hB hJin hMd n
    let B₀ := (restrictLieFunctor H.incl hJin hJad).obj ((restrictCompactFunctor s).obj T)
    let S := tensorProduct W B₀ hB
    letI := S.coaction
    letI := V.coaction
    ∃ f : (T ⟶ (zuckermanDerived hK hM s.coordinate.toCoalgHom.toLinearMap n).obj V)
      →ₗ[ℂ] Hom ℂ B S.V V.V, Function.Injective f := by
  letI := enoughInjectives hM
  let T₀ := (restrictCompactFunctor s).obj T
  letI : FiniteDimensional ℂ T₀.V := inferInstanceAs (FiniteDimensional ℂ T.V)
  let R := (tensorRight (finiteDualModule hB T₀) hB).obj V
  let E := relativePairCochainComplex H M J hM hJad hB hJin hMd R hJ
  let e := zuckermanCompactHomIsoRelativeCohomology H M J hM hJad hB hJin hMd hJ hBred
    s hK hKfull hAred T V (InjectiveResolution.of V) n
  let j := relativePairCochainTensorHomEquiv H J hM hJad hB hJin hMd hJ T₀ V n
  obtain ⟨a,ha⟩ := (E.homologyπ n).hom.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective _).mp inferInstance))
  have hi : Function.LeftInverse (E.homologyπ n).hom a := LinearMap.congr_fun ha
  have hm : Function.Injective (E.iCycles n).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  exact ⟨j.symm.toLinearMap.comp ((E.iCycles n).hom.comp
    (a.comp e.toLinearEquiv.toLinearMap)),
    j.symm.injective.comp (hm.comp (hi.injective.comp e.toLinearEquiv.injective))⟩

end LieCochain

end ClassicalFPP
