import AlgebraicFPP.ReductiveLevis
import ClassicalFPP.SphericalMomentsIntegral
import ClassicalFPP.QuotientCoordinateConjugation

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open RationalComodule CompactHecke

variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A]
    [CommRing B] [HopfAlgebra ℂ B]
local notation "C" => ℂ ⊗[ℝ] A

namespace CompactRealization

variable (K : CompactRealization A) [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
local notation "γ" => CoordinateConjugation.complexification A

/-- The regular functions on a closed algebraic subgroup are separated by
complex points in characteristic zero. -/
theorem quotient_points (r : (C) →ₐc[ℂ] B) (hs : Function.Surjective r) :
    AlgebraicPointsSeparate B := by
  letI : Algebra.FiniteType ℂ B := Algebra.FiniteType.of_surjective r.toAlgHom hs
  exact fun _ _ h ↦ (affine B).separates fun p ↦ h p.ofConv

include K in
/-- A subgroup of a compact real form whose defining ideal is invariant
under conjugation admits a normalized two-sided integral. -/
theorem subgroup_integral (r : (C) →ₐc[ℂ] B) (hs : Function.Surjective r)
    (hr : ∀ x, r x = 0 → r ((γ).equiv x) = 0) :
    ∃ Λ : Module.Dual ℂ B, Λ 1 = 1 ∧ IsLeftIntegral (toConv Λ) ∧
      ∀ t : Points B, ∀ b,
        Λ (atPoint t.ofConv (inferInstance : TauCeti.Comodule ℂ B B) b) = Λ b := by
  have hB := quotient_points r hs
  let δ := (γ).quotient r hs hr
  exact SphericalMoments.exists_integral hB
    (K.subgroup_reductive hB δ r hs ((γ).quotient_apply r hs hr))

end CompactRealization
end ClassicalFPP.ABPTV
