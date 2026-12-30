import ClassicalFPP.BernsteinTensorGenerator
import ClassicalFPP.BernsteinCompactGeneration
import ClassicalFPP.PairTensorCoinvariantAdjunction
import ClassicalFPP.RegularHomTranslation
import ClassicalFPP.LeftDerivedCoherence

noncomputable section

open CategoryTheory WithConv TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.Representations
open scoped TensorProduct

namespace ClassicalFPP.PairHecke

universe u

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
  {T U : Representations.{u} P} [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ U.V]
  (e : T ≅ U)

local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "R" => restrictCompactFunctor r
local notation "F" => tensorRight T hC
local notation "F'" => tensorRight U hC
local notation "F₀" => tensorRight (restrictCompact r T) hB
local notation "F₀'" => tensorRight (restrictCompact r U) hB
local notation "p" => bernsteinTensorProjectionIso D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB
local notation "uT" => tensorRightFactorNatTrans hC (@Iso.hom (Representations P) _ T U e)
local notation "u₀" => tensorRightFactorNatTrans hB
  (CategoryTheory.Functor.map (R) (@Iso.hom (Representations P) _ T U e))
local notation "ξ" => CompactHecke.regularDensityEquiv D hD hDfin i₀ h₀
local notation "ρ" => compactTensorQuotient D hD hDfin P hP
local notation "M" => bernsteinTmul D hD hDfin S hS hSfin r hP hQ

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
set_option backward.isDefEq.respectTransparency false in
/-- Changing the finite tensor factor by a pair isomorphism commutes with
the ordinary Bernstein tensor projection. -/
theorem bernsteinTensorProjection_factorIso (X : Representations.{u} Q) :
    (uT).app ((Ind).obj X) ≫ ((p) U).hom.app X =
      ((p) T).hom.app X ≫ (Ind).map ((u₀).app X) := by
  let Y := (F₀).obj X
  let Z := (F₀').obj X
  let f : (F).obj ((Ind).obj X) ⟶ (Ind).obj Z :=
    (uT).app ((Ind).obj X) ≫ ((p) U).hom.app X
  let g : (F).obj ((Ind).obj X) ⟶ (Ind).obj Z :=
    ((p) T).hom.app X ≫ (Ind).map ((u₀).app X)
  change f = g
  apply hom_ext
  apply TensorProduct.ext'
  intro v t
  let G := bernsteinCompactGenerator D hD hDfin S hS hSfin r hP hQ X
  obtain ⟨w, rfl⟩ := bernsteinCompactGenerator_surjective D hD hDfin S hS hSfin r hP hQ X v
  let L := ((TensorProduct.mk ℂ ((Ind).obj X).V T.V).flip t).comp G
  have h : (linearMap f).comp L = (linearMap g).comp L := by
    apply TensorProduct.ext'
    intro a x
    obtain ⟨z, rfl⟩ := (ξ).surjective a
    let b := Module.finBasis ℂ T.V
    let E : T.V ≃ₗ[ℂ] U.V := LinearEquiv.ofLinearMap (linearMap e.hom) (linearMap e.inv)
      (congrArg linearMap e.inv_hom_id) (congrArg linearMap e.hom_inv_id)
    let c := b.map E
    let _ := T.coaction
    let _ := U.coaction
    let d (i : Fin (Module.finrank ℂ T.V)) := matrixCoefficient (C := C) (b.coord i) t
    have hmc (i : Fin (Module.finrank ℂ T.V)) :
        matrixCoefficient (C := C) (c.coord i) (linearMap e.hom t) = d i := by
      apply hC
      intro p'
      let q : WithConv (C →ₐ[ℂ] ℂ) := toConv p'
      have hn := atPoint_natural p' (linearMap e.hom) (morphism_intertwines e.hom).2.symm t
      change q.ofConv (matrixCoefficient (C := C) (c.coord i) (linearMap e.hom t)) =
        q.ofConv (matrixCoefficient (C := C) (b.coord i) t)
      rw [matrixCoefficient_atPoint U.coaction q, matrixCoefficient_atPoint T.coaction q]
      change c.coord i (atPoint p' U.coaction (E t)) = b.coord i (atPoint p' T.coaction t)
      have hnat : atPoint p' U.coaction (E t) = E (atPoint p' T.coaction t) := hn
      rw [hnat]
      change b.coord i (E.symm (E (atPoint p' T.coaction t))) = _
      rw [E.symm_apply_apply]
    let pT := linearMap (((p) T).hom.app X)
    let pU := linearMap (((p) U).hom.app X)
    let m := linearMap ((Ind).map ((u₀).app X))
    have hT : pT ((M) X ((ρ) ((ξ) z)) x ⊗ₜ[ℂ] t) =
        ∑ i, (M) Y ((ρ) ((ξ) (z * d i))) (x ⊗ₜ[ℂ] b i) :=
      bernsteinTensorProjection_compactGenerator D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB T b X z x t
    have hU := bernsteinTensorProjection_compactGenerator D hD hDfin S hS hSfin r hP hQ
      i₀ h₀ hC hB U c X z x (linearMap e.hom t)
    change pU ((M) X ((ρ) ((ξ) z)) x ⊗ₜ[ℂ] linearMap e.hom t) =
      m (pT ((M) X ((ρ) ((ξ) z)) x ⊗ₜ[ℂ] t))
    rw [hT, map_sum]
    refine hU.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [hmc]
    let q := (u₀).app X
    exact (bernsteinMap_tmul D hD hDfin S hS hSfin r hP hQ Y (linearMap q)
      (morphism_intertwines q) ((ρ) ((ξ) (z * d i))) (x ⊗ₜ[ℂ] b i)).symm
  exact LinearMap.congr_fun h w

section Derived

variable [EnoughProjectives (Representations.{u} Q)]

local notation "LInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ
local notation "pD" => bernsteinDerivedTensorIsoObj D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB

local instance coefficientFinite : FiniteDimensional ℂ (restrictCompact r T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local instance otherCoefficientFinite : FiniteDimensional ℂ (restrictCompact r U).V :=
  inferInstanceAs (FiniteDimensional ℂ U.V)
local instance coefficientProjects : (F₀).PreservesProjectiveObjects :=
  tensorRight_preservesProjectiveObjects hB (restrictCompact r T)
local instance otherCoefficientProjects : (F₀').PreservesProjectiveObjects :=
  tensorRight_preservesProjectiveObjects hB (restrictCompact r U)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Changing the finite tensor factor commutes with the Bernstein tensor
projection in each left derived degree. -/
theorem bernsteinDerivedTensorProjection_factorIso {X : Representations.{u} Q}
    (P' : ProjectiveResolution X) (n : ℕ) :
    (uT).app (((LInd) n).obj X) ≫ ((pD) U P' n).hom =
      ((pD) T P' n).hom ≫ ((LInd) n).map ((u₀).app X) :=
  LeftDerived.projectionIsoObj_natural_comparison ((p) T) ((p) U) (uT) (u₀)
    (bernsteinTensorProjection_factorIso D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB e) P' n

end Derived

end ClassicalFPP.PairHecke
