import ClassicalFPP.RationalPointSeparation
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SymplecticSchemeSmooth
import Mathlib.AlgebraicGeometry.Properties

/-! Complex points separate the full symplectic coordinate algebra. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory Langlands.ClassicalAndExceptionalGroups
open TauCeti.GeneralLinear ClassicalFPP.RationalComodule
open scoped CategoryTheory.MonObj MonoidalCategory

namespace ClassicalFPP.SectionFive

open MonObj MonoidalCategory CartesianMonoidalCategory in
private theorem reduced_of_group_reduced_open {k : Type*} [Field k] [IsAlgClosed k]
    {G : Scheme} (f : G ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [GrpObj (Over.mk f)] (U : G.Opens)
    (hU : (U : Set G).Nonempty) (hred : AlgebraicGeometry.IsReduced U.toScheme) :
    AlgebraicGeometry.IsReduced G := by
  let : JacobsonSpace G := LocallyOfFiniteType.jacobsonSpace f
  let C := {V : G.Opens // AlgebraicGeometry.IsReduced V.toScheme}
  let W : G.Opens := ⨆ V : C, V.val
  have hcover : W = ⊤ := by
    rw [← TopologicalSpace.Opens.coe_eq_univ, ← not_ne_iff, ← Set.nonempty_compl]
    intro hbad
    obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints hbad W.2.isClosed_compl.isLocallyClosed
    obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints hU U.2.isLocallyClosed
    let x' : 𝟙_ _ ⟶ Over.mk f := Over.homMk _ ((pointEquivClosedPoint f).symm ⟨x, hxc⟩).2
    let y' : 𝟙_ _ ⟶ Over.mk f := Over.homMk _ ((pointEquivClosedPoint f).symm ⟨y, hyc⟩).2
    let α := (GrpObj.mulRight (A := Over.mk f) x').symm ≪≫ (GrpObj.mulRight (A := Over.mk f) y')
    have hα : x' ≫ α.hom = y' := by
      dsimp only [Iso.trans_hom, Iso.symm_hom, α]
      rw [← Category.assoc, ← Iso.eq_comp_inv]
      simp [comp_lift_assoc]
    have hxy : α.hom.left x = y := by
      simpa [x', y', pointEquivClosedPoint] using congr(($hα).left (IsLocalRing.closedPoint k))
    let V : G.Opens := α.hom.left ⁻¹ᵁ U
    have hV : AlgebraicGeometry.IsReduced V.toScheme := by
      let := hred
      exact isReduced_of_isOpenImmersion (α.hom.left ∣_ U)
    have hxV : x ∈ V := by
      change α.hom.left x ∈ U
      rw [hxy]
      exact hy
    exact hx ((le_iSup (fun V : C ↦ V.val) ⟨V, hV⟩) hxV)
  let 𝒰 := G.openCoverOfIsOpenCover (fun V : C ↦ V.val) hcover
  let : ∀ i : 𝒰.I₀, AlgebraicGeometry.IsReduced (𝒰.X i) := fun i ↦ i.property
  exact IsReduced.of_openCover G 𝒰

theorem symplecticCoordinateAlgebra_isReduced (r : ℕ) :
    _root_.IsReduced (symplecticCoordinateAlgebra ℂ r) := by
  let X := ((symplecticGroupScheme ℂ r).X.left : Scheme)
  let f := (symplecticGroupScheme ℂ r).X.hom
  let U := symplecticBlockOpen ℂ r
  let : Smooth f := symplecticGroupScheme_smooth ℂ r
  let : GrpObj (Over.mk f) := show GrpObj (symplecticGroupScheme ℂ r).X from inferInstance
  let : IsDomain (CoordinateRing ℂ r) :=
    Localization.Away.isDomain (Matrix.det_mvPolynomialX_ne_zero (Fin r) ℂ)
  let : IsDomain (coordinateHopfAlgebra ℂ r) :=
    (coordinateHopfAlgebraAlgEquiv ℂ r).symm.toRingEquiv.isDomain
  let : IsDomain (symplecticBlockParameterAlgebra ℂ r) := inferInstance
  have hred : AlgebraicGeometry.IsReduced U.toScheme :=
    isReduced_of_isOpenImmersion (symplecticBlockOpenIso ℂ r).hom
  have hU : (U : Set X).Nonempty := by
    obtain ⟨x⟩ : Nonempty (PrimeSpectrum (symplecticBlockParameterAlgebra ℂ r)) := inferInstance
    let y := (symplecticBlockOpenIso ℂ r).inv x
    exact ⟨y.val, y.property⟩
  have hX : AlgebraicGeometry.IsReduced X := reduced_of_group_reduced_open f U hU hred
  exact (affine_isReduced_iff (CommRingCat.of (symplecticCoordinateAlgebra ℂ r))).mp hX

theorem symplecticCoordinateAlgebraicPointsSeparate (r : ℕ) :
    AlgebraicPointsSeparate (symplecticCoordinateAlgebra ℂ r) := by
  let := symplecticCoordinateAlgebra_isReduced r
  exact algebraicPointsSeparate_of_reduced_finiteType _

end ClassicalFPP.SectionFive
