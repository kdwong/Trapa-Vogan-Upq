import ClassicalFPP.CompletedRestriction

noncomputable section

open scoped DirectSum TensorProduct

namespace ClassicalFPP.BalancedTensor

private theorem tensorLocalHomEquiv_apply
    {A R M N W I : Type*} [NonUnitalRing A] [Module ℂ A] [NonUnitalRing R] [Module ℂ R]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [AddCommGroup W] [Module ℂ W]
    (right : R →ₗ[ℂ] Module.End ℂ M) (left : R →ₗ[ℂ] Module.End ℂ N)
    (a : A →ₙₐ[ℂ] Module.End ℂ M) (b : A →ₙₐ[ℂ] Module.End ℂ W)
    (ha : ∀ x r m, a x (right r m) = right r (a x m))
    (hr : ∀ r s m, right (r * s) m = right s (right r m))
    (e : Finset I → R) (he : ∀ r, ∃ s, ∀ t, s ⊆ t → e t * r = r)
    (hsource : ∀ n, ∃ s, ∀ t, s ⊆ t → left (e t) n = n)
    (f : intertwiners (leftAction right left a ha) b) (n : N) (m : M) :
    (((((tensorHomEquiv right left a b ha hr).trans
      (localHomEquiv (homAction right a b ha hr) e he left hsource)) f).1 n).1).1 m =
        f.1 (mk right left m n) := rfl

end ClassicalFPP.BalancedTensor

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
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation] (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)

local notation "ℋ" => algebra D hD hDfin P hP
local notation "ℋ₀" => algebra S hS hSfin Q hQ
local notation "R" => restrictionRightLinear D hD hDfin S hS hSfin r hP hQ
local notation "L" => NonUnitalAlgHom.lmul ℂ ℋ
local notation "hcomm" => (fun a b y ↦ Eq.symm (restrictionRightLinear_left D hD hDfin S hS hSfin r hP hQ b a y))
local notation "hright" => restrictionRightLinear_mul D hD hDfin S hS hSfin r hP hQ
local notation "e₀" => (fun t ↦ tensorQuotient S hS hSfin Q hQ (1 ⊗ₜ[ℂ] CompactHecke.localUnit S hS t))
local notation "hunit" => exists_left_localUnit S hS hSfin Q hQ

variable (Y : Representations.{u} P)

local notation "aY" => action D hD hDfin hP Y

local notation "completedAct" => completedHomAction D hD hDfin S hS hSfin r hP hQ Y

variable (X : Representations.{u} Q)

local notation "aX" => action S hS hSfin hQ X
local notation "aInd" => bernsteinAction D hD hDfin S hS hSfin r hP hQ X
local notation "aRes" => completedRestrictionAction D hD hDfin S hS hSfin r hP hQ Y

/-- Bernstein induction is left adjoint to completed restriction on Hecke intertwiners. -/
def bernsteinCompletedHeckeHomEquiv :
    BalancedTensor.intertwiners
      (X := bernsteinCarrier D hD hDfin S hS hSfin r hP hQ X) (Y := Y.V) aInd aY ≃ₗ[ℂ]
    BalancedTensor.intertwiners (X := X.V)
      (Y := completedRestrictionCarrier D hD hDfin S hS hSfin r hP hQ Y) aX aRes := by
  let LX : ℋ₀ →ₗ[ℂ] Module.End ℂ X.V :=
    { toFun := aX, map_add' := map_add aX, map_smul' := map_smul aX }
  exact (BalancedTensor.tensorHomEquiv R LX L aY hcomm hright).trans
    (BalancedTensor.localHomEquiv completedAct e₀ hunit aX
      (exists_localUnit_pairAction S hS hSfin hQ X))

abbrev bernsteinCompletedHeckeHomEquiv_apply
    (F : BalancedTensor.intertwiners
      (X := bernsteinCarrier D hD hDfin S hS hSfin r hP hQ X) (Y := Y.V) aInd aY) (x : X.V) (k : ℋ) :=
  let LX : ℋ₀ →ₗ[ℂ] Module.End ℂ X.V :=
    { toFun := aX, map_add' := map_add aX, map_smul' := map_smul aX }
  BalancedTensor.tensorLocalHomEquiv_apply R LX L aY hcomm hright e₀ hunit
    (exists_localUnit_pairAction S hS hSfin hQ X) F x k

end ClassicalFPP.PairHecke
