import ClassicalFPP.BernsteinTensorReciprocity

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.PairHecke

open ClassicalFPP.Representations

universe u

private theorem tensorTranspose_eval {A g : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation]
    (hA : AlgebraicPointsSeparate A) (T : Representations.{u} P) [FiniteDimensional ℂ T.V]
    {X Y : Representations.{u} P} (f : tensorProduct X T hA ⟶ Y) (x : X.V) (t : T.V) :
    tensorDualEval hA T Y (linearMap ((tensorDualAdjunction hA T).homEquiv X Y f) x) t =
      linearMap f (x ⊗ₜ[ℂ] t) := by
  rw [tensorDualAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact tensorDualHomLinearEquiv_apply_eval hA T f x t

variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]

local notation "CR" => completedRestrictionFunctor D hD hDfin S hS hSfin r hP hQ
local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "T₀" => restrictCompact r T
local notation "F₀" => tensorRight (T₀) hB
local notation "G" => tensorRight (finiteDualModule hC T) hC
local notation "G₀" => tensorRight (finiteDualModule hB (T₀)) hB
local notation "incl" => completedRestrictionInclusion D hD hDfin S hS hSfin r hP hQ
local notation "ξ" => CompactHecke.regularDensityEquiv D hD hDfin i₀ h₀
local notation "iK" => compactInclusion D hD hDfin P hP
local notation "p" => bernsteinTensorProjectionIso D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB T
local notation "q" => completedRestrictionTensorDualNatIso D hD hDfin S hS hSfin
  r hP hQ i₀ h₀ hC hB T
local notation "M" => bernsteinCompletedHomEquiv D hD hDfin S hS hSfin r hP hQ

local instance tensorGeneratorRestrictedFinite : FiniteDimensional ℂ (T₀).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

set_option maxHeartbeats 1150000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse tensor comparison on completed restriction is evaluated on
compact densities by summing its finite tensor coordinates. -/
theorem completedRestrictionTensorInverse_density_sum {J : Type*} [Fintype J] [DecidableEq J]
    (b : Module.Basis J ℂ T.V) (Y : Representations.{u} P) (w : (((G₀).obj ((CR).obj Y))).V)
    (a : C) (t : T.V) :
    let _ := T.coaction
    tensorDualEval hC T Y
        ((((incl) ((G).obj Y)) (linearMap ((q).inv.app Y) w)).val ((iK) ((ξ) a))) t =
      ∑ j, (((incl) Y) (tensorDualEval hB (T₀) ((CR).obj Y) w (b j))).val
        ((iK) ((ξ) (a * matrixCoefficient (C := C) (b.coord j) t))) := by
  let _ := T.coaction
  let E := tensorDualEval hB (T₀) ((CR).obj Y)
  let v (j : J) := E w (b j)
  have hw : w = ∑ j, v j ⊗ₜ[ℂ] b.coord j := by
    apply E.injective
    apply b.ext
    intro k
    let ev : ((T₀).V →ₗ[ℂ] ((CR).obj Y).V) →ₗ[ℂ] ((CR).obj Y).V := LinearMap.applyₗ (R := ℂ) (b k)
    have hs := (congrArg ev (map_sum E (fun j ↦ v j ⊗ₜ[ℂ] b.coord j) Finset.univ)).trans
      (map_sum ev (fun j ↦ E (v j ⊗ₜ[ℂ] b.coord j)) Finset.univ)
    have ht := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) ↦
      tensorDualEval_tmul hB (T₀) ((CR).obj Y) (v j) (b.coord j) (b k))
    have he : (∑ j, b.coord j (b k) • v j) = v k := by
      simp [Module.Basis.coord_apply, Finsupp.single_apply]
    exact (hs.trans (ht.trans he)).symm
  let ev : RegularCompletion D hD hDfin hP ((G).obj Y) →ₗ[ℂ] ((G).obj Y).V :=
    (LinearMap.applyₗ (R := ℂ) ((iK) ((ξ) a))).comp
      (RegularCompletion D hD hDfin hP ((G).obj Y)).subtype
  let L := ((LinearMap.applyₗ (R := ℂ) t).comp (tensorDualEval hC T Y).toLinearMap).comp
    (ev.comp (((incl) ((G).obj Y)).comp (linearMap ((q).inv.app Y))))
  change L w = _
  rw [congrArg L hw, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact completedRestrictionTensorInverse_density D hD hDfin S hS hSfin r hP hQ Y
    i₀ h₀ hC hB T (v j) (b.coord j) a t

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 6000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Bernstein tensor projection on a compact density generator is
given by multiplication of the density by matrix coefficients. -/
theorem bernsteinTensorProjection_compactGenerator {J : Type*} [Fintype J] [DecidableEq J]
    (b : Module.Basis J ℂ T.V) (X : Representations.{u} Q) (a : C) (x : X.V) (t : T.V) :
    let _ := T.coaction
    linearMap ((p).hom.app X)
        (bernsteinTmul D hD hDfin S hS hSfin r hP hQ X ((iK) ((ξ) a)) x ⊗ₜ[ℂ] t) =
      ∑ j, bernsteinTmul D hD hDfin S hS hSfin r hP hQ ((F₀).obj X)
        ((iK) ((ξ) (a * matrixCoefficient (C := C) (b.coord j) t))) (x ⊗ₜ[ℂ] b j) := by
  let _ := T.coaction
  let X₀ := (F₀).obj X
  let Y := (Ind).obj X₀
  let f := (tensorDualAdjunction hC T).homEquiv ((Ind).obj X) Y ((p).hom.app X)
  let A := bernsteinCompletedAdjunction D hD hDfin S hS hSfin r hP hQ
  let b₀ := tensorDualAdjunction hB (T₀)
  let g := (M) X₀ Y (𝟙 Y)
  let h := b₀.homEquiv X ((CR).obj Y) g
  have hA (X' : Representations.{u} Q) (Y' : Representations.{u} P) (z : (Ind).obj X' ⟶ Y') :
      A.homEquiv X' Y' z = (M) X' Y' z := by
    simp only [A, bernsteinCompletedAdjunction, Adjunction.adjunctionOfEquivRight,
      Adjunction.mkOfHomEquiv_homEquiv]
    rfl
  have hr := bernsteinTensorProjection_reciprocity D hD hDfin S hS hSfin r hP hQ
    i₀ h₀ hC hB T X Y (𝟙 Y)
  change A.homEquiv X ((G).obj Y)
      ((tensorDualAdjunction hC T).homEquiv ((Ind).obj X) Y ((p).hom.app X ≫ 𝟙 Y)) ≫
      (q).hom.app Y = b₀.homEquiv X ((CR).obj Y) (A.homEquiv X₀ Y (𝟙 Y)) at hr
  have hpId : (p).hom.app X ≫ 𝟙 Y = (p).hom.app X := Category.comp_id _
  rw [hpId, hA X ((G).obj Y), hA X₀ Y] at hr
  change ((M) X ((G).obj Y) f) ≫ (q).hom.app Y = h at hr
  have hr' : (M) X ((G).obj Y) f = h ≫ (q).inv.app Y := by
    let j := (M) X ((G).obj Y) f
    have hq : (q).hom.app Y ≫ (q).inv.app Y = 𝟙 ((CR).obj ((G).obj Y)) :=
      Iso.hom_inv_id_app (q) Y
    calc
      j = j ≫ 𝟙 ((CR).obj ((G).obj Y)) := (Category.comp_id j).symm
      _ = j ≫ (q).hom.app Y ≫ (q).inv.app Y := congrArg (j ≫ ·) hq.symm
      _ = (j ≫ (q).hom.app Y) ≫ (q).inv.app Y := (Category.assoc _ _ _).symm
      _ = h ≫ (q).inv.app Y := congrArg (· ≫ (q).inv.app Y) hr
  let w := linearMap h x
  have hf := bernsteinCompletedHomEquiv_apply D hD hDfin S hS hSfin r hP hQ
    X ((G).obj Y) f x ((iK) ((ξ) a))
  rw [hr'] at hf
  change (((incl) ((G).obj Y)) (linearMap ((q).inv.app Y) w)).val ((iK) ((ξ) a)) =
    linearMap f (bernsteinTmul D hD hDfin S hS hSfin r hP hQ X ((iK) ((ξ) a)) x) at hf
  have hleft := (congrArg (fun z : ((G).obj Y).V ↦ tensorDualEval hC T Y z t) hf).trans
    (tensorTranspose_eval hC T ((p).hom.app X)
      (bernsteinTmul D hD hDfin S hS hSfin r hP hQ X ((iK) ((ξ) a)) x) t)
  refine hleft.symm.trans
    ((completedRestrictionTensorInverse_density_sum D hD hDfin S hS hSfin r hP hQ
      i₀ h₀ hC hB T b Y w a t).trans ?_)
  apply Finset.sum_congr rfl
  intro j _
  have hj : tensorDualEval hB (T₀) ((CR).obj Y) w (b j) = linearMap g (x ⊗ₜ[ℂ] b j) :=
    tensorTranspose_eval hB (T₀) g x (b j)
  rw [hj]
  exact bernsteinCompletedHomEquiv_apply D hD hDfin S hS hSfin r hP hQ
    X₀ Y (𝟙 Y) (x ⊗ₜ[ℂ] b j)
    ((iK) ((ξ) (a * matrixCoefficient (C := C) (b.coord j) t)))

end ClassicalFPP.PairHecke
