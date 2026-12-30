import SharedGK.Modules.Basic
import ClassicalFPP.RightInductionCrossCompactAction
import ClassicalFPP.LieRestrictionTensorEvaluation
import ClassicalFPP.CompactCoinvariantTensorCoherence

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.RationalInduction
open scoped TensorProduct

namespace ClassicalFPP.Representations

universe u

section FiniteRestriction

variable {A B g : Type u} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q) (T : Representations.{u} P) [FiniteDimensional ℂ T.V]

theorem finiteDimensional_restrictCompact : FiniteDimensional ℂ (restrictCompact r T).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)

theorem finiteDimensional_restrictCompactFunctor_obj :
    FiniteDimensional ℂ ((restrictCompactFunctor r).obj T).V :=
  finiteDimensional_restrictCompact r T

end FiniteRestriction

attribute [local instance] finiteDimensional_restrictCompact finiteDimensional_restrictCompactFunctor_obj

section Compact

variable {A B g : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (hA : AlgebraicPointsSeparate A) (hB : AlgebraicPointsSeparate B)

local notation:max "G" T:arg => tensorRight (finiteDualModule hB T) hB

/-- Evaluation of the dual of a coefficient map is precomposition. -/
theorem tensorDualEval_factorMap {T T' : Representations.{u} Q}
    [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ T'.V]
    (b : T' ⟶ T) (V : Representations.{u} Q) (z : ((G T).obj V).V) (t : T'.V) :
    tensorDualEval hB T' V
        (linearMap (tensorRightFactorMap hB V (finiteDualModuleMap hB b)) z) t =
      tensorDualEval hB T V z (linearMap b t) := by
  let L : (V.V ⊗[ℂ] Module.Dual ℂ T.V) →ₗ[ℂ] V.V :=
    ((tensorDualEval hB T' V).toLinearMap.flip t).comp
      (linearMap (tensorRightFactorMap hB V (finiteDualModuleMap hB b)))
  let R : (V.V ⊗[ℂ] Module.Dual ℂ T.V) →ₗ[ℂ] V.V :=
    (tensorDualEval hB T V).toLinearMap.flip (linearMap b t)
  have h : L = R := by
    apply TensorProduct.ext'
    intro v φ
    exact (tensorDualEval_tmul hB T' V v (φ.comp (linearMap b)) t).trans
      (tensorDualEval_tmul hB T V v φ (linearMap b t)).symm
  exact LinearMap.congr_fun h z

private def afterCoefficient (F G₁ : Representations.{u} Q ⥤ Representations.{u} Q)
    (V : Representations.{u} Q) (a : V ⟶ F.obj V) :
    (G₁.obj V).V →ₗ[ℂ] ((F ⋙ G₁).obj V).V :=
  linearMap (G₁.map a)

private theorem eval_afterCoefficient (F : Representations.{u} Q ⥤ Representations.{u} Q)
    (T : Representations.{u} Q) [FiniteDimensional ℂ T.V]
    (V : Representations.{u} Q) (a : V ⟶ F.obj V) (z : ((G T).obj V).V) (v : T.V) :
    tensorDualEval hB T (F.obj V) (afterCoefficient F (G T) V a z) v =
      linearMap a (tensorDualEval hB T V z v) :=
  tensorDualEval_map hB T a z v

variable (r : GKCoordinates.CompactRestriction P Q)
  (T U : Representations.{u} P) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ U.V]

local notation "T₀" => restrictCompact r T
local notation "U₀" => restrictCompact r U
local notation "TU₀" => restrictCompact r (tensorProduct T U hA)

local instance : FiniteDimensional ℂ (TU₀).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))
local instance : FiniteDimensional ℂ (tensorProduct (T₀) (U₀) hB).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))
local instance : FiniteDimensional ℂ (((tensorRight U hA) ⋙ restrictCompactFunctor r).obj T).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))
local instance : FiniteDimensional ℂ ((restrictCompactFunctor r ⋙ tensorRight (U₀) hB).obj T).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] U.V))

/-- Compact restriction does not change the successive evaluations of a
tensor with two finite contragredients. -/
theorem restrictCompactTensorDualCompIso_eval
    (V : Representations.{u} Q) (z : (((G (U₀)) ⋙ (G (T₀))).obj V).V)
    (t : T.V) (u : U.V) :
    tensorDualEval hB (TU₀) V
        (linearMap ((restrictCompactTensorDualCompIso r hA hB T U).hom.app V) z)
        (t ⊗ₜ[ℂ] u) =
      tensorDualEval hB (U₀) V (tensorDualEval hB (T₀) ((G (U₀)).obj V) z t) u := by
  let a := (tensorDualCompIso hB (T₀) (U₀)).hom.app V
  let e : (TU₀) ≅ tensorProduct (T₀) (U₀) hB := (restrictCompactTensorIso r hA hB U).app T
  change tensorDualEval hB (TU₀) V
      (linearMap (tensorRightFactorMap hB V (finiteDualModuleMap hB e.hom)) (linearMap a z))
      (t ⊗ₜ[ℂ] u) = _
  exact (tensorDualEval_factorMap hB e.hom V (linearMap a z) (t ⊗ₜ[ℂ] u)).trans
    (tensorDualCompIso_eval hB (T₀) (U₀) V z t u)


variable {T' : Representations.{u} P} [FiniteDimensional ℂ T'.V]

local notation "T₁" => restrictCompact r T'
local notation "L" => restrictCompactFunctor r

/-- A coefficient obtained from a tensor product of two compact types
acts by applying the second factor to the evaluation at the first. -/
theorem compactCrossTensorEvaluation
    (V : Representations.{u} Q)
    (a : V ⟶ (G (U₀)).obj V)
    (d : U.V →ₗ[ℂ] Module.End ℂ V.V)
    (ha : ∀ (v : V.V) (x : U.V), tensorDualEval hB (U₀) V (linearMap a v) x = d x v)
    (b : T' ⟶ tensorProduct T U hA) (z : ((G (T₀)).obj V).V) (v' : T'.V) :
    tensorDualEval hB (T₁) V
      (linearMap (((G (T₀)).map a ≫
        (restrictCompactTensorDualCompIso r hA hB T U).hom.app V) ≫
        tensorRightFactorMap hB V (finiteDualModuleMap hB ((L).map b))) z) v' =
      TensorProduct.lift (d.flip ∘ₗ tensorDualEval hB (T₀) V z) (linearMap b v') := by
  let k := restrictCompactTensorDualCompIso r hA hB T U
  let b₀ : (T₁) ⟶ (TU₀) := (L).map b
  let z₁ := afterCoefficient (G (U₀)) (G (T₀)) V a z
  let w := linearMap (k.hom.app V) z₁
  let F := tensorDualEval hB (TU₀) V w
  let F' := TensorProduct.lift (d.flip ∘ₗ tensorDualEval hB (T₀) V z)
  have hF : F = F' := by
    apply TensorProduct.ext'
    intro v x
    have h₁ := restrictCompactTensorDualCompIso_eval hA hB r T U V z₁ v x
    have h₂ := eval_afterCoefficient hB (G (U₀)) (T₀) V a z v
    have h₃ := congrArg (fun y ↦ tensorDualEval hB (U₀) V y x) h₂
    exact h₁.trans (h₃.trans (ha _ x))
  exact (tensorDualEval_factorMap hB b₀ V w v').trans (LinearMap.congr_fun hF (linearMap b v'))

end Compact
end ClassicalFPP.Representations
