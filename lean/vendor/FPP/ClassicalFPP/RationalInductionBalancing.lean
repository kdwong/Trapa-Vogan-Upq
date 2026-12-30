import ClassicalFPP.RationalInducedPair

noncomputable section

open TauCeti.Comodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.RationalInduction

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type u} [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {H : LieSubalgebra ℂ g} {P : GKCoordinates B g} [P.Presentation] {Q : GKCoordinates B H} [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (V : Representations.{u} P) (Z : Representations.{u} Q)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "i" => UniversalEnvelopingAlgebra.ι ℂ

include hder in
/-- Equivariance for the left tangent action and for the diagonal compact
coaction imply the balancing relation for the right tangent action. -/
theorem balances_tangent_of_colinear
    (F : U ⊗[ℂ] V.V →ₗ[ℂ] Z.V)
    (hF : letI := EnvelopingCoaction.comodule P.adjoint hP
      letI := V.coaction
      letI := tensor ℂ B U V.V
      (F.rTensor B).comp (coact (C := B)) = Z.coact.comp F)
    (hLie : ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (u : U) (v : V.V),
      F ((i (P.inclusion D) * u) ⊗ₜ[ℂ] v) = Z.action (Q.inclusion D) (F (u ⊗ₜ[ℂ] v)))
    (D : AlgebraicGroupLieAlgebra ℂ B) (u : U) (v : V.V) :
    F ((u * i (P.inclusion D)) ⊗ₜ[ℂ] v) =
      F (u ⊗ₜ[ℂ] V.action (P.inclusion D) v) := by
  let _ := EnvelopingCoaction.comodule P.adjoint hP
  let _ := V.coaction
  let _ := Z.coaction
  let _ := tensor ℂ B U V.V
  let q : Hom ℂ B (U ⊗[ℂ] V.V) Z.V := ⟨F, hF⟩
  have hn := RationalComodule.differential_natural D q (u ⊗ₜ[ℂ] v)
  have hd := (LinearMap.congr_fun (Z.differential D) (F (u ⊗ₜ[ℂ] v))).trans hn
  rw [RationalComodule.differential_tensor,
    EnvelopingCoaction.differential_adjoint P.adjoint hP D (P.inclusion D) (hder D),
    ← LinearMap.congr_fun (V.differential D) v] at hd
  let x := i (P.inclusion D)
  change Z.action (Q.inclusion D) (F (u ⊗ₜ[ℂ] v)) =
    F (((x * u - u * x) ⊗ₜ[ℂ] v) + u ⊗ₜ[ℂ] V.action (P.inclusion D) v) at hd
  rw [TensorProduct.sub_tmul, map_add, map_sub, hLie] at hd
  rw [sub_add_eq_add_sub] at hd
  exact add_left_cancel (eq_sub_iff_add_eq.mp hd)

end ClassicalFPP.RationalInduction
