import ClassicalFPP.LieRestrictionTensor
import ClassicalFPP.AdjointPairAction

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

variable {B g h : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates B g} [P.Presentation] {Q : GKCoordinates B h} [Q.Presentation]
  (j : h →ₗ⁅ℂ⁆ g) (hj : j.comp Q.inclusion = P.inclusion)
  (ha : (j.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp j.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]

local notation "L" => restrictLieFunctor j hj ha
local notation "S" => Functor.obj (L) T
local instance restrictedFinite : FiniteDimensional ℂ (S).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

/-- The tensor transpose recovers evaluation after pairing with the tensor factor. -/
theorem transposeTensorEvaluation_apply
    {A l : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing l] [LieAlgebra ℂ l]
    {P' : GKCoordinates A l} [P'.Presentation] (hA : AlgebraicPointsSeparate A)
    (U : Representations.{u} P') [FiniteDimensional ℂ U.V]
    (ν : tensorRight U hA ⟶ 𝟭 (Representations.{u} P'))
    (X : Representations.{u} P') (x : X.V) (t : U.V) :
    tensorDualEval hA U X (linearMap ((transposeTensorEvaluation hA U ν).app X) x) t =
      linearMap (ν.app X) (x ⊗ₜ[ℂ] t) := by
  change tensorDualEval hA U X
      (linearMap ((tensorDualAdjunction hA U).homEquiv X X (ν.app X)) x) t = _
  rw [tensorDualAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact tensorDualHomLinearEquiv_apply_eval hA U (ν.app X) x t

set_option backward.isDefEq.respectTransparency false in
/-- The transpose of an evaluation is its expansion in a finite dual basis. -/
theorem transposeTensorEvaluation_sum
    {A l : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing l] [LieAlgebra ℂ l]
    {P' : GKCoordinates A l} [P'.Presentation] (hA : AlgebraicPointsSeparate A)
    (U : Representations.{u} P') [FiniteDimensional ℂ U.V]
    (ν : tensorRight U hA ⟶ 𝟭 (Representations.{u} P'))
    {J : Type*} [Fintype J] [DecidableEq J] (b : Module.Basis J ℂ U.V)
    (X : Representations.{u} P') (x : X.V) :
    linearMap ((transposeTensorEvaluation hA U ν).app X) x =
      ∑ j, linearMap (ν.app X) (x ⊗ₜ[ℂ] b j) ⊗ₜ[ℂ] b.coord j := by
  apply (tensorDualEval hA U X).injective
  apply b.ext
  intro k
  rw [transposeTensorEvaluation_apply hA U ν X x (b k)]
  let E := (LinearMap.applyₗ (R := ℂ) (b k)).comp (tensorDualEval hA U X).toLinearMap
  change _ = E (∑ j, linearMap (ν.app X) (x ⊗ₜ[ℂ] b j) ⊗ₜ[ℂ] b.coord j)
  rw [map_sum]
  have h := Finset.sum_congr rfl (s₂ := Finset.univ) (fun j (_ : j ∈ Finset.univ) ↦
    tensorDualEval_tmul hA U X (linearMap (ν.app X) (x ⊗ₜ[ℂ] b j)) (b.coord j) (b k))
  change (∑ j, E (linearMap (ν.app X) (x ⊗ₜ[ℂ] b j) ⊗ₜ[ℂ] b.coord j)) = _ at h
  rw [h]
  simp [Module.Basis.coord_apply, Finsupp.single_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The contragredient tensor comparison for Lie restriction fixes the underlying tensors. -/
theorem restrictLieTensorDualIso_hom_apply (X : Representations.{u} P)
    (z : (tensorProduct X (finiteDualModule hB T) hB).V) :
    linearMap ((restrictLieTensorDualIso j hj ha hB T).hom.app X) z = z := by
  let G := tensorRight (finiteDualModule hB (S)) hB
  let m : (tensorProduct X (finiteDualModule hB T) hB).V →ₗ[ℂ] (G.obj ((L).obj X)).V :=
    linearMap ((restrictLieTensorDualIso j hj ha hB T).hom.app X)
  have hm : m = LinearMap.id := by
    apply TensorProduct.ext'
    intro x φ
    rfl
  exact LinearMap.congr_fun hm z

set_option maxHeartbeats 1150000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the Lie algebra action commutes with transposition of
a tensor evaluation when the original evaluations agree under restriction. -/
theorem restrictLie_transposeTensorEvaluation
    (μ : tensorRight T hB ⟶ 𝟭 (Representations.{u} P))
    (ν : tensorRight (S) hB ⟶ 𝟭 (Representations.{u} Q))
    (X : Representations.{u} P)
    (hμ : (L).map (μ.app X) =
      (restrictLieTensorIso j hj ha hB T).hom.app X ≫ ν.app ((L).obj X)) :
    (L).map ((transposeTensorEvaluation hB T μ).app X) ≫
      (restrictLieTensorDualIso j hj ha hB T).hom.app X =
    (transposeTensorEvaluation hB (S) ν).app ((L).obj X) := by
  let Y := (L).obj X
  let e := restrictLieTensorDualIso j hj ha hB T
  let f := transposeTensorEvaluation hB T μ
  let k := transposeTensorEvaluation hB (S) ν
  apply hom_ext
  apply LinearMap.ext
  intro x
  apply (tensorDualEval hB (S) Y).injective
  apply LinearMap.ext
  intro t
  change tensorDualEval hB (S) Y (linearMap (e.hom.app X) (linearMap (f.app X) x)) t =
    tensorDualEval hB (S) Y (linearMap (k.app Y) x) t
  rw [restrictLieTensorDualIso_hom_apply j hj ha hB T X]
  change tensorDualEval hB T X (linearMap (f.app X) x) t =
    tensorDualEval hB (S) Y (linearMap (k.app Y) x) t
  have hμt := congrArg (fun a : (L).obj (tensorProduct X T hB) ⟶ Y ↦
    linearMap a (x ⊗ₜ[ℂ] t)) hμ
  exact (transposeTensorEvaluation_apply hB T μ X x t).trans
    (hμt.trans (transposeTensorEvaluation_apply hB (S) ν Y x t).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Transposition carries a change of the tensor coefficient by precomposition
to postcomposition by the contragredient. -/
theorem transposeTensorEvaluation_factor
    {A l : Type u} [CommRing A] [HopfAlgebra ℂ A] [LieRing l] [LieAlgebra ℂ l]
    {P' : GKCoordinates A l} [P'.Presentation] (hA : AlgebraicPointsSeparate A)
    {U U' : Representations.{u} P'} [FiniteDimensional ℂ U.V] [FiniteDimensional ℂ U'.V]
    (e : U ⟶ U')
    (μ : tensorRight U hA ⟶ 𝟭 (Representations.{u} P'))
    (ν : tensorRight U' hA ⟶ 𝟭 (Representations.{u} P'))
    (X : Representations.{u} P')
    (h : tensorRightFactorMap hA X e ≫ ν.app X = μ.app X) :
    (transposeTensorEvaluation hA U' ν).app X ≫ tensorRightFactorMap hA X (finiteDualModuleMap hA e) =
      (transposeTensorEvaluation hA U μ).app X := by
  change (tensorDualAdjunction hA U').homEquiv X X (ν.app X) ≫
      tensorRightFactorMap hA X (finiteDualModuleMap hA e) =
    (tensorDualAdjunction hA U).homEquiv X X (μ.app X)
  rw [tensorDualAdjunction, tensorDualAdjunction, Adjunction.mkOfHomEquiv_homEquiv,
    Adjunction.mkOfHomEquiv_homEquiv]
  exact (tensorDualHomLinearEquiv_precomp_factor hA e (ν.app X)).symm.trans
    (congrArg (tensorDualHomLinearEquiv hA U X X) h)

end ClassicalFPP.Representations
