import ClassicalFPP.SectionFourContentLeviUnitarity

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

section Products
variable {B g κ : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g}

private theorem tangent_groupLike_product (s : Finset κ) (f : κ → GroupLike ℂ B)
    (D : AlgebraicGroupLieAlgebra ℂ B) :
    tangentFunctional B D ((∏ i ∈ s, f i : GroupLike ℂ B) : B) =
      ∑ i ∈ s, tangentFunctional B D (f i : B) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, GroupLike.val_one, Finset.sum_empty]
    have h := tangentFunctional_mul (B := B) D 1 1
    have he : Coalgebra.counit (R := ℂ) (1 : B) = 1 :=
      map_one (Bialgebra.counitAlgHom ℂ B)
    simp only [one_mul, he, mul_one] at h
    linear_combination -h
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, GroupLike.val_mul,
      tangentFunctional_mul, ih, (f i).isGroupLikeElem_val.counit_eq_one,
      (∏ j ∈ s, f j).isGroupLikeElem_val.counit_eq_one, one_mul, mul_one]

/-- A finite product of algebraic pair characters, with the sum of
their differentials on the same original Lie algebra. -/
def finitePairCharacterProduct (s : Finset κ) (f : κ → PairCharacter P) : PairCharacter P where
  value := ∏ i ∈ s, (f i).value
  differential :=
    { toLinearMap := ∑ i ∈ s, (f i).differential.toLinearMap
      map_lie' := by
        intro x y
        change (∑ i ∈ s, (f i).differential.toLinearMap) ⁅x, y⁆ =
          ⁅(∑ i ∈ s, (f i).differential.toLinearMap) x,
            (∑ i ∈ s, (f i).differential.toLinearMap) y⁆
        simp only [LinearMap.sum_apply]
        change (∑ i ∈ s, (f i).differential ⁅x, y⁆) = _
        simp only [LieHom.map_lie, Ring.lie_def, mul_comm, sub_self,
          Finset.sum_const_zero] }
  adjoint := by
    intro x
    change (LinearMap.rTensorHom B (∑ i ∈ s, (f i).differential.toLinearMap))
      (P.adjoint.coact x) = ((∑ i ∈ s, (f i).differential.toLinearMap) x) ⊗ₜ[ℂ] (1 : B)
    rw [map_sum]
    simp only [LinearMap.sum_apply, TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl (fun i _ ↦ (f i).adjoint x)
  tangent := by
    intro D
    change (∑ i ∈ s, (f i).differential.toLinearMap) (P.inclusion D) = _
    simp only [LinearMap.sum_apply]
    rw [tangent_groupLike_product]
    exact Finset.sum_congr rfl (fun i _ ↦ (f i).tangent D)

theorem finitePairCharacterProduct_unitary (s : Finset κ) (f : κ → PairCharacter P)
    (γ : PairConjugation P) (hf : ∀ i ∈ s, (f i).IsUnitary γ) :
    (finitePairCharacterProduct s f).IsUnitary γ := by
  constructor
  · intro x
    change (∑ i ∈ s, (f i).differential.toLinearMap) (γ.lie x) =
      -conj ((∑ i ∈ s, (f i).differential.toLinearMap) x)
    simp only [LinearMap.sum_apply]
    rw [map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i hi ↦ (hf i hi).1 x)
  · intro p
    have hp (q : B →ₐ[ℂ] ℂ) :
        q ((∏ i ∈ s, (f i).value : GroupLike ℂ B) : B) =
          ∏ i ∈ s, q ((f i).value : B) := by
      change q ((GroupLike.valMonoidHom ℂ B) (∏ i ∈ s, (f i).value)) = _
      rw [map_prod (GroupLike.valMonoidHom ℂ B), map_prod]
      rfl
    change conj (((γ.coordinate.point p).ofConv)
      ((∏ i ∈ s, (f i).value : GroupLike ℂ B) : B)) *
        p.ofConv ((∏ i ∈ s, (f i).value : GroupLike ℂ B) : B) = 1
    rw [hp, hp, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun i hi ↦ (hf i hi).2 p)

end Products

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

/-- The common determinant power on every actual positive-content
factor; the zero-content factor has trivial character. -/
def originalCommonDeterminantCharacter (μ : Fin n → ℤ) :
    PairCharacter (originalGradedLeviPair n (signedContent μ)) :=
  finitePairCharacterProduct (originalPositiveContentLevels μ)
    (fun a ↦ originalContentLeviDeterminantCharacter n (signedContent μ) a)

theorem originalCommonDeterminant_unitary
    (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
    (hreal : (originalSymplecticCartanPair n).AdjointDefinedOverReal) :
    (originalCommonDeterminantCharacter n μ).IsUnitary
      ((originalContentParabolic n μ hμ hc).leviPairConjugation hreal) := by
  apply finitePairCharacterProduct_unitary
  intro a ha
  exact originalContentParabolicDeterminant_unitary n a (Finset.mem_filter.mp ha).2 μ hμ hc hreal

end ClassicalFPP.SectionFour
