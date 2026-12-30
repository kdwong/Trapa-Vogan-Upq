import ClassicalFPP.ZuckermanTensorProjection

noncomputable section
open CategoryTheory ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations
universe u
variable {C B g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  (r : GKCoordinates.CompactRestriction P Q)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} P) [FiniteDimensional ℂ T.V]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "Res" => restrictCompactFunctor r
local notation "Γ" => zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap
local notation "T₀" => restrictCompact r T
local instance zuckermanReciprocityFinite : FiniteDimensional ℂ (T₀).V :=
  inferInstanceAs (FiniteDimensional ℂ T.V)
local notation "F" => tensorRight T hC
local notation "G₀" => tensorRight (finiteDualModule hB (T₀)) hB
local notation "a" => restrictCompactZuckermanAdjunction r hP
local notation "b" => tensorDualAdjunction hC T
local notation "c" => tensorDualAdjunction hB (T₀)
local notation "p" => zuckermanTensorDualIso r hC hB T hP
local notation "e" => restrictCompactTensorIso r hC hB T

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Zuckerman reciprocity carries the tensor projection to tensor transposition after restriction. -/
theorem zuckermanTensorDualIso_reciprocity (X : Representations.{u} P) (Y : Representations.{u} Q)
    (f : (F).obj X ⟶ (Γ).obj Y) :
    ((a).homEquiv X ((G₀).obj Y)).symm
        ((b).homEquiv X ((Γ).obj Y) f ≫ (p).hom.app Y) =
      (c).homEquiv ((Res).obj X) Y
        ((e).inv.app X ≫ ((a).homEquiv ((F).obj X) Y).symm f) := by
  let A := ((b).comp (a)).ofNatIsoLeft (e)
  let B := (a).comp (c)
  let z := (b).homEquiv X ((Γ).obj Y) f
  have h : (B.homEquiv X Y).symm (z ≫ (A.rightAdjointUniq B).hom.app Y) =
      (A.homEquiv X Y).symm z := by
    exact (B.homEquiv_naturality_left_symm z _).trans
      ((congrArg (fun k ↦ (Res ⋙ tensorRight (T₀) hB).map z ≫ k)
        (Adjunction.homEquiv_symm_rightAdjointUniq_hom_app A B Y)).trans
        (A.homEquiv_counit X Y z).symm)
  dsimp only [A, B] at h
  rw [Adjunction.homEquiv_ofNatIsoLeft_symm_apply, Adjunction.comp_homEquiv,
    Adjunction.comp_homEquiv] at h
  change ((c).homEquiv ((Res).obj X) Y).symm
      (((a).homEquiv X ((G₀).obj Y)).symm (z ≫ (p).hom.app Y)) =
    (e).inv.app X ≫ ((a).homEquiv ((F).obj X) Y).symm (((b).homEquiv X ((Γ).obj Y)).symm z) at h
  rw [Equiv.symm_apply_apply] at h
  exact ((c).homEquiv ((Res).obj X) Y).symm_apply_eq.mp h

end ClassicalFPP.Representations
