import ClassicalFPP.BernsteinTensorGenerator
import ClassicalFPP.BernsteinCompactGeneration
import ClassicalFPP.PairFiniteDualRestriction
import ClassicalFPP.PairTensorMatrixCoefficient
import ClassicalFPP.LieRestrictionTensorEvaluation
import ClassicalFPP.LeftDerivedCoherence

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.Representations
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
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]

local notation "T₀" => restrictCompact r T
local notation "Tᵛ" => finiteDualModule hC T
local instance bernsteinCurriedRestrictedFinite : FiniteDimensional ℂ (T₀).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local notation "T₀ᵛ" => finiteDualModule hB (T₀)
local notation "F" => tensorRight T hC
local notation "F₀" => tensorRight (T₀) hB
local notation "G" => tensorRight (Tᵛ) hC
local notation "G₀" => tensorRight (T₀ᵛ) hB
local notation "Ind" => bernsteinFunctor D hD hDfin S hS hSfin r hP hQ
local notation "p" => bernsteinTensorProjectionIso D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB
local notation "ξ" => CompactHecke.regularDensityEquiv D hD hDfin i₀ h₀
local notation "ρ" => compactTensorQuotient D hD hDfin P hP
local notation "M" => bernsteinTmul D hD hDfin S hS hSfin r hP hQ

/-- The Bernstein tensor projection with the contragredient of the restricted
factor as the inducing tensor coefficient. -/
def bernsteinTensorContragredientProjection : (Ind) ⋙ (G) ≅ (G₀) ⋙ (Ind) :=
  (p) (Tᵛ) ≪≫ Functor.isoWhiskerRight
    (tensorRightFactorIso hB (restrictCompactFiniteDualIso r hC hB T)) (Ind)

local notation "q" => bernsteinTensorContragredientProjection D hD hDfin S hS hSfin r hP hQ
  i₀ h₀ hC hB T

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem bernsteinTensorContragredientProjection_generator
    {J : Type*} [Fintype J] [DecidableEq J] (b : Module.Basis J ℂ (Tᵛ).V)
    (X : Representations.{u} Q) (z : C) (x : X.V) (φ : (Tᵛ).V) :
    let _ := (Tᵛ).coaction
    linearMap ((q).hom.app X) ((M) X ((ρ) ((ξ) z)) x ⊗ₜ[ℂ] φ) =
      ∑ j, (M) ((G₀).obj X) ((ρ) ((ξ) (z * matrixCoefficient (C := C) (b.coord j) φ)))
        (x ⊗ₜ[ℂ] b j) := by
  let _ := (Tᵛ).coaction
  let Y := (tensorRight (restrictCompact r (Tᵛ)) hB).obj X
  let f := tensorRightFactorMap hB X (restrictCompactFiniteDualIso r hC hB T).hom
  let m := linearMap ((Ind).map f)
  have h := bernsteinTensorProjection_compactGenerator D hD hDfin S hS hSfin r hP hQ
    i₀ h₀ hC hB (Tᵛ) b X z x φ
  change m (linearMap (((p) (Tᵛ)).hom.app X) ((M) X ((ρ) ((ξ) z)) x ⊗ₜ[ℂ] φ)) = _
  refine (congrArg m h).trans ((map_sum m _ Finset.univ).trans ?_)
  apply Finset.sum_congr rfl
  intro j _
  exact bernsteinMap_tmul D hD hDfin S hS hSfin r hP hQ Y (linearMap f)
    (morphism_intertwines f) ((ρ) ((ξ) (z * matrixCoefficient (C := C) (b.coord j) φ)))
    (x ⊗ₜ[ℂ] b j)

variable (μ : tensorRight T hC ⟶ 𝟭 (Representations.{u} P))
  (ν : tensorRight (restrictCompact r T) hB ⟶ 𝟭 (Representations.{u} Q))

local notation "μᵛ" => transposeTensorEvaluation hC T μ
local notation "νᵛ" => transposeTensorEvaluation hB (T₀) ν

set_option maxHeartbeats 3300000 in
set_option maxRecDepth 6500 in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the Bernstein projections with evaluation implies
compatibility with the transpose of evaluation. -/
theorem bernsteinTensorProjection_transpose
    (h : ∀ X, ((p) T).hom.app X ≫ (Ind).map (ν.app X) = μ.app ((Ind).obj X))
    (X : Representations.{u} Q) :
    (μᵛ).app ((Ind).obj X) ≫ (q).hom.app X = (Ind).map ((νᵛ).app X) := by
  let Y := (G₀).obj X
  let f := (μᵛ).app ((Ind).obj X) ≫ (q).hom.app X
  let g := (Ind).map ((νᵛ).app X)
  let G' := bernsteinCompactGenerator D hD hDfin S hS hSfin r hP hQ X
  have eq : (linearMap f).comp G' = (linearMap g).comp G' := by
    apply TensorProduct.ext'
    intro a x
    obtain ⟨z, rfl⟩ := (ξ).surjective a
    let b := Module.finBasis ℂ T.V
    let _ := T.coaction
    let _ : TauCeti.Comodule ℂ C (Module.Dual ℂ T.V) := (Tᵛ).coaction
    let v := (M) X ((ρ) ((ξ) z)) x
    let w (j : Fin (Module.finrank ℂ T.V)) := linearMap (ν.app X) (x ⊗ₜ[ℂ] b j)
    let c (j i : Fin (Module.finrank ℂ T.V)) := matrixCoefficient (C := C) (b.coord j) (b i)
    let d (k i : Fin (Module.finrank ℂ T.V)) :=
      matrixCoefficient (C := C) (b.dualBasis.coord k) (b.coord i)
    let L (j k : Fin (Module.finrank ℂ T.V)) : C →ₗ[ℂ] ((Ind).obj Y).V :=
      ((LinearMap.applyₗ (R := ℂ) (w j ⊗ₜ[ℂ] b.coord k)).comp
        (bernsteinTmulLinear D hD hDfin S hS hSfin r hP hQ Y)).comp ((ρ).comp (ξ).toLinearMap)
    have hμ (i : Fin (Module.finrank ℂ T.V)) :
        linearMap (μ.app ((Ind).obj X)) (v ⊗ₜ[ℂ] b i) =
          ∑ j, (M) X ((ρ) ((ξ) (z * c j i))) (w j) := by
      have hm := congrArg (fun m : (F).obj ((Ind).obj X) ⟶ (Ind).obj X ↦
        linearMap m (v ⊗ₜ[ℂ] b i)) (h X)
      let n := linearMap ((Ind).map (ν.app X))
      have hp := bernsteinTensorProjection_compactGenerator D hD hDfin S hS hSfin r hP hQ
        i₀ h₀ hC hB T b X z x (b i)
      refine hm.symm.trans ((congrArg n hp).trans ((map_sum n _ Finset.univ).trans ?_))
      apply Finset.sum_congr rfl
      intro j _
      exact bernsteinMap_tmul D hD hDfin S hS hSfin r hP hQ ((F₀).obj X) (linearMap (ν.app X))
        (morphism_intertwines (ν.app X)) ((ρ) ((ξ) (z * c j i))) (x ⊗ₜ[ℂ] b j)
    let Q' := linearMap ((q).hom.app X)
    have hQ' (j i : Fin (Module.finrank ℂ T.V)) :
        Q' ((M) X ((ρ) ((ξ) (z * c j i))) (w j) ⊗ₜ[ℂ] b.coord i) =
          ∑ k, L j k (z * (c j i * d k i)) := by
      have hn := bernsteinTensorContragredientProjection_generator D hD hDfin S hS hSfin r hP hQ
        i₀ h₀ hC hB T b.dualBasis X (z * c j i) (w j) (b.coord i)
      refine hn.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
      erw [show b.dualBasis k = b.coord k from congrFun (Module.Basis.coe_dualBasis b) k]
      change L j k ((z * c j i) * d k i) = L j k (z * (c j i * d k i))
      exact congrArg (L j k) (mul_assoc _ _ _)
    have hRight : linearMap g v = ∑ j, L j j z := by
      have hg := bernsteinMap_tmul D hD hDfin S hS hSfin r hP hQ X (linearMap ((νᵛ).app X))
        (morphism_intertwines ((νᵛ).app X)) ((ρ) ((ξ) z)) x
      have hn := transposeTensorEvaluation_sum hB (T₀) ν b X x
      let m := bernsteinTmulLinear D hD hDfin S hS hSfin r hP hQ Y ((ρ) ((ξ) z))
      exact hg.trans ((congrArg m hn).trans (map_sum m _ Finset.univ))
    change Q' (linearMap ((μᵛ).app ((Ind).obj X)) v) = linearMap g v
    rw [hRight, transposeTensorEvaluation_sum hC T μ b ((Ind).obj X) v, map_sum]
    have hLeft : (∑ i, Q' (linearMap (μ.app ((Ind).obj X)) (v ⊗ₜ[ℂ] b i) ⊗ₜ[ℂ] b.coord i)) =
        ∑ i, ∑ j, ∑ k, L j k (z * (c j i * d k i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hμ i, TensorProduct.sum_tmul, map_sum]
      exact Finset.sum_congr rfl (fun j _ ↦ hQ' j i)
    rw [hLeft, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    have hsum (k : Fin (Module.finrank ℂ T.V)) :
        (∑ i, L j k (z * (c j i * d k i))) = b.coord j (b k) • L j k z := by
      erw [← map_sum, ← Finset.mul_sum, matrixCoefficient_dual_inverse hC T b j k]
      simp only [Algebra.mul_smul_comm, mul_one, map_smul]
    refine (Finset.sum_congr rfl (fun k _ ↦ hsum k)).trans ?_
    simp [Module.Basis.coord_apply, Finsupp.single_apply]
  apply hom_ext
  exact LinearMap.ext fun v ↦ by
    obtain ⟨w, rfl⟩ := bernsteinCompactGenerator_surjective D hD hDfin S hS hSfin r hP hQ X v
    exact LinearMap.congr_fun eq w

section Derived

variable [EnoughProjectives (Representations.{u} Q)]

local instance contragredientPreservesProjectives : (G₀).PreservesProjectiveObjects :=
  tensorRight_preservesProjectiveObjects hB (T₀ᵛ)

local notation "LInd" => bernsteinDerived D hD hDfin S hS hSfin r hP hQ

/-- The contragredient Bernstein projection on a given projective resolution. -/
def bernsteinDerivedContragredientProjectionObj {X : Representations.{u} Q}
    (J : ProjectiveResolution X) (n : ℕ) :
    (G).obj (((LInd) n).obj X) ≅ ((LInd) n).obj ((G₀).obj X) :=
  LeftDerived.projectionIsoObj (Ind) (G) (G₀) (q) n J

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Derived projection with the contragredient coefficient is the ordinary derived
tensor projection followed by the derived restriction isomorphism on the coefficient. -/
theorem bernsteinDerivedContragredientProjectionObj_hom {X : Representations.{u} Q}
    (J : ProjectiveResolution X) (n : ℕ) :
    (bernsteinDerivedContragredientProjectionObj D hD hDfin S hS hSfin r hP hQ
      i₀ h₀ hC hB T J n).hom =
    (bernsteinDerivedTensorIsoObj D hD hDfin S hS hSfin r hP hQ
      i₀ h₀ hC hB (Tᵛ) J n).hom ≫
      ((LInd) n).map (tensorRightFactorMap hB X (restrictCompactFiniteDualIso r hC hB T).hom) := by
  let U := restrictCompact r (Tᵛ)
  let _ : FiniteDimensional ℂ U.V := inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ T.V))
  let _ : (tensorRight U hB).PreservesProjectiveObjects := tensorRight_preservesProjectiveObjects hB U
  let d := (tensorRightFactorIso hB (restrictCompactFiniteDualIso r hC hB T)).hom
  have h := LeftDerived.projectionIsoObj_natural_comparison ((p) (Tᵛ)) (q) (𝟙 (G)) d
    (fun Y ↦ by
      change 𝟙 ((G).obj ((Ind).obj Y)) ≫ ((p) (Tᵛ)).hom.app Y ≫ (Ind).map (d.app Y) = _
      exact Category.id_comp _) J n
  rw [NatTrans.id_app, Category.id_comp] at h
  exact h

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The derived Bernstein projection carries the transpose of the evaluation
on the induced module to the derived map of the inducing transpose. -/
theorem bernsteinDerivedTensorProjection_transpose
    (h : ∀ X, ((p) T).hom.app X ≫ (Ind).map (ν.app X) = μ.app ((Ind).obj X))
    {X : Representations.{u} Q}
    (J : ProjectiveResolution X) (n : ℕ) :
    (μᵛ).app (((LInd) n).obj X) ≫
      (bernsteinDerivedContragredientProjectionObj D hD hDfin S hS hSfin r hP hQ
        i₀ h₀ hC hB T J n).hom =
    ((LInd) n).map ((νᵛ).app X) :=
  LeftDerived.projectionIsoObj_coevaluation_compatibility (Ind) (G) (G₀) (q) n (μᵛ) (νᵛ)
    (bernsteinTensorProjection_transpose D hD hDfin S hS hSfin r hP hQ i₀ h₀ hC hB T μ ν h) J

end Derived

end ClassicalFPP.PairHecke
