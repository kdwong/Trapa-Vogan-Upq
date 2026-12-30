import ClassicalFPP.ZuckermanLieRestrictionTensor
import ClassicalFPP.ZuckermanAdjointAction

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.RationalInduction

attribute [local instance 100] LieRing.ofAssociativeRing
universe u

variable {C B g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation]
  {P₀ : GKCoordinates C H} [P₀.Presentation] {Q₀ : GKCoordinates B H} [Q₀.Presentation]
  (r : GKCoordinates.CompactRestriction P Q) (s : GKCoordinates.CompactRestriction P₀ Q₀)
  (hrs : r.coordinate.toAlgHom = s.coordinate.toAlgHom)
  (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hp : (H.incl.toLinearMap.rTensor C).comp P₀.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hq : (H.incl.toLinearMap.rTensor B).comp Q₀.adjoint.coact =
    Q.adjoint.coact.comp H.incl.toLinearMap)
  (ip : H.incl.comp P₀.inclusion = P.inclusion)
  (iq : H.incl.comp Q₀.inclusion = Q.inclusion)
  (dp : letI := P.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ C) (x : g),
      coactComponent (tangentFunctional C d) x = ⁅P.inclusion d, x⁆)
  (dq : letI := Q.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B d) x = ⁅Q.inclusion d, x⁆)
  (hP₀ : EnvelopingCoaction.PreservesBracket P₀.adjoint)
  (hQ₀ : EnvelopingCoaction.PreservesBracket Q₀.adjoint)

local notation "L" => restrictLieFunctor H.incl ip hp
local notation "L₀" => restrictLieFunctor H.incl iq hq
local notation "T" => adjointModule P hP dp
local notation "T₀" => restrictCompact r (T)
local notation "Tₖ" => CategoryTheory.Functor.obj (L) (T)
local notation "T₀ₖ" => restrictCompact s (Tₖ)

local instance zachAdjointFinite : FiniteDimensional ℂ (T).V :=
  inferInstanceAs (FiniteDimensional ℂ g)
local instance zachRestrictedAdjointFinite : FiniteDimensional ℂ (T₀).V :=
  inferInstanceAs (FiniteDimensional ℂ g)
local instance zachCompactAdjointFinite : FiniteDimensional ℂ (Tₖ).V :=
  inferInstanceAs (FiniteDimensional ℂ g)
local instance zachCompactRestrictedAdjointFinite : FiniteDimensional ℂ (T₀ₖ).V :=
  inferInstanceAs (FiniteDimensional ℂ g)

local notation "Γ" => zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap
local notation "Γₖ" => zuckermanDerived hP₀ hQ₀ s.coordinate.toCoalgHom.toLinearMap
local notation "Θ" => zuckermanDerivedLieRestrictionIso H r s hrs hB hP hQ hp hq ip iq dp dq hP₀ hQ₀
local notation "e" => restrictLieTensorDualIso H.incl ip hp hC (T)
local notation "k" => zuckermanLieRestrictionCoefficientIso H r s hrs hB hp hq ip iq (T)
local notation "μ" => adjointActionCurried P hP dp hC
local notation "ν" => transposeTensorEvaluation hB (T₀) (restrictedAdjointAction r hP dp hB)
local notation "Gₖ" => tensorRight (finiteDualModule hC (Tₖ)) hC

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 6500 in
set_option backward.isDefEq.respectTransparency false in
/-- Under Lie restriction, the transpose of the ambient action on derived
Zuckerman induction is the compact derived image of the restricted inducing transpose. -/
theorem zuckermanDerivedLieRestriction_adjoint (Y : Representations.{u} Q)
    (I : CategoryTheory.InjectiveResolution Y) (n : ℕ) :
    (L).map ((μ).app (((Γ) n).obj Y)) ≫ (e).hom.app (((Γ) n).obj Y) ≫
      (Gₖ).map (((Θ) n).hom.app Y) ≫
      (zuckermanDerivedTensorDualIsoObj s hC hB (Tₖ) hP₀ hQ₀ ((L₀).obj Y)
        (zuckermanLieRestrictionResolution H hQ hq iq dq Y I) n).hom =
    ((Θ) n).hom.app Y ≫ ((Γₖ) n).map ((L₀).map ((ν).app Y) ≫ (k).hom.app Y) := by
  let Γ₁ := (Γ) n
  let Γ₂ := (Γₖ) n
  let Y₀ := (L₀).obj Y
  let μ₀ := (μ).app (Γ₁.obj Y)
  let a := (ν).app Y
  let p := (zuckermanDerivedTensorDualIsoObj r hC hB (T) hP hQ Y I n).hom
  let q := (zuckermanDerivedTensorDualIsoObj s hC hB (Tₖ) hP₀ hQ₀ Y₀
    (zuckermanLieRestrictionResolution H hQ hq iq dq Y I) n).hom
  let c := ((Θ) n).hom
  have hp₁ : μ₀ ≫ p = Γ₁.map a := zuckermanDerived_adjointAction r hP dp hC hB hQ Y I n
  have h₁ : (e).hom.app (Γ₁.obj Y) ≫ (Gₖ).map (c.app Y) ≫ q =
      (L).map p ≫ c.app _ ≫ Γ₂.map ((k).hom.app Y) :=
    (zuckermanDerivedLieRestrictionTensor_square H r s hrs hC hB hP hQ hp hq ip iq
      dp dq hP₀ (T) hQ₀ Y I n).symm
  have h₂ : (L).map μ₀ ≫ (L).map p = (L).map (Γ₁.map a) :=
    ((L).map_comp μ₀ p).symm.trans (congrArg ((L).map) hp₁)
  have h₃ : (L).map (Γ₁.map a) ≫ c.app _ = c.app Y ≫ Γ₂.map ((L₀).map a) :=
    c.naturality a
  change (L).map μ₀ ≫ (e).hom.app (Γ₁.obj Y) ≫ (Gₖ).map (c.app Y) ≫ q =
    c.app Y ≫ Γ₂.map ((L₀).map a ≫ (k).hom.app Y)
  rw [h₁, reassoc_of% h₂, reassoc_of% h₃, Γ₂.map_comp]

end ClassicalFPP.RationalInduction
