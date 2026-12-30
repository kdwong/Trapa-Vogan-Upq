import ClassicalFPP.ComplexCoordinateConjugation
import ClassicalFPP.QuotientCoordinateConjugation
import ClassicalFPP.ParabolicCompactGrading

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- Complex conjugation on the ambient Lie algebra, as a semilinear equivalence. -/
def realLieConjugation (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    (ℂ ⊗[ℝ] L) ≃ₛₗ[starRingEnd ℂ] (ℂ ⊗[ℝ] L) where
  toFun := complexificationConjugation L
  invFun := complexificationConjugation L
  left_inv := complexificationConjugation_involutive L
  right_inv := complexificationConjugation_involutive L
  map_add' := map_add (complexificationConjugation L)
  map_smul' := complexificationConjugation_smul L

local notation "κ" => realLieConjugation g₀
local notation "γ" => CoordinateConjugation.complexification A₀

/-- The adjoint coaction is defined over the real forms of the Lie algebra and coordinate algebra. -/
def CartanPair.AdjointDefinedOverReal (P : CartanPair A₀ g₀) : Prop :=
  ∀ x, P.adjoint.coact (κ x) = TensorProduct.congr κ (γ).equiv (P.adjoint.coact x)

namespace ProperThetaStableParabolic

variable {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "r" => Q.restriction
local notation "H" => (Q.grading : 𝔤)
local notation "t" => (P.adjoint.coact H - H ⊗ₜ[ℂ] (1 : A))
local notation "T" => TensorProduct.congr κ (CoordinateConjugation.equiv γ)

private abbrev coefficient (f : Module.Dual ℂ 𝔤) (z : 𝔤 ⊗[ℂ] A) : A :=
  TensorProduct.lid ℂ A (f.rTensor A z)

private def conjugateFunctional (f : Module.Dual ℂ 𝔤) : Module.Dual ℂ 𝔤 :=
  { toFun := fun x ↦ conj (f (κ x))
    map_add' := fun x y ↦ by simp
    map_smul' := fun z x ↦ by simp [map_smulₛₗ] }

private theorem coefficient_conjugate (f : Module.Dual ℂ 𝔤) (z : 𝔤 ⊗[ℂ] A) :
    (γ).equiv (coefficient f z) = coefficient (conjugateFunctional f) (T z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp [coefficient]
  | add z w hz hw => simp only [coefficient, map_add, hz, hw]
  | tmul x b =>
    simp only [coefficient, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smulₛₗ,
      TensorProduct.congr_tmul]
    have he : conjugateFunctional f (κ x) = conj (f x) := by
      change conj (f (complexificationConjugation g₀ (complexificationConjugation g₀ x))) = _
      rw [complexificationConjugation_involutive]
    rw [he]

private theorem gradingTensor_conjugate (hP : P.AdjointDefinedOverReal) : T t = -t := by
  have hH : κ H = -H := Q.conjugation_grading
  rw [map_sub, ← hP H, TensorProduct.congr_tmul, hH, (γ).map_one,
    map_neg, TensorProduct.neg_tmul, neg_sub]
  abel

private theorem conjugation_preserves_restriction_kernel (hP : P.AdjointDefinedOverReal) :
    ∀ a, r a = 0 → r ((γ).equiv a) = 0 := by
  intro a ha
  have hm : a ∈ RingHom.ker (r).toAlgHom.toRingHom := ha
  rw [Q.restriction_kernel] at hm
  change a ∈ Ideal.span (Set.range fun f : Module.Dual ℂ 𝔤 ↦ coefficient f t) at hm
  clear ha
  induction hm using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨f, rfl⟩ := ha
    rw [coefficient_conjugate, Q.gradingTensor_conjugate hP]
    have he : coefficient (conjugateFunctional f) t ∈ RingHom.ker (r).toAlgHom.toRingHom := by
      rw [Q.restriction_kernel]
      change _ ∈ Ideal.span (Set.range fun f : Module.Dual ℂ 𝔤 ↦ coefficient f t)
      exact Ideal.subset_span ⟨conjugateFunctional f, rfl⟩
    change r (coefficient (conjugateFunctional f) t) = 0 at he
    simp only [coefficient, map_neg] at he ⊢
    rw [he, neg_zero]
  | zero => simp
  | add a b _ _ ha hb => rw [(γ).equiv.map_add, map_add (r), ha, hb, add_zero]
  | smul b a _ ha =>
    change r ((γ).equiv (b * a)) = 0
    rw [(γ).map_mul, map_mul (r), ha, mul_zero]

/-- The real coordinate conjugation descends to the compact Levi of the parabolic. -/
def compactLeviCoordinateConjugation (hP : P.AdjointDefinedOverReal) : CoordinateConjugation B :=
  (γ).quotient r Q.restriction_surjective (Q.conjugation_preserves_restriction_kernel hP)

@[simp] theorem compactLeviCoordinateConjugation_apply (hP : P.AdjointDefinedOverReal) (a : A) :
    (Q.compactLeviCoordinateConjugation hP).equiv (r a) = r ((γ).equiv a) :=
  (γ).quotient_apply r Q.restriction_surjective (Q.conjugation_preserves_restriction_kernel hP) a

end ProperThetaStableParabolic
end ClassicalFPP
