import ClassicalFPP.ZuckermanLieRestrictionAdjoint
import ClassicalFPP.EnvelopingActionAlong

noncomputable section

set_option quotPrecheck false

open CategoryTheory ClassicalFPP.Representations ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.RationalInduction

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
  (E : Representations.{u} P) [FiniteDimensional ℂ E.V]

local notation "L" => restrictLieFunctor H.incl ip hp
local notation "L₀" => restrictLieFunctor H.incl iq hq
local notation "E₀" => restrictCompact r E
local notation "Eₖ" => (L).obj E
local notation "Γ" => zuckermanDerived hP hQ r.coordinate.toCoalgHom.toLinearMap
local notation "Γₖ" => zuckermanDerived hP₀ hQ₀ s.coordinate.toCoalgHom.toLinearMap
local notation "Θ" => zuckermanDerivedLieRestrictionIso H r s hrs hB hP hQ hp hq ip iq dp dq hP₀ hQ₀
local notation "e" => restrictLieTensorDualIso H.incl ip hp hC E
local notation "k" => zuckermanLieRestrictionCoefficientIso H r s hrs hB hp hq ip iq E
local notation "Gₖ" => tensorRight (finiteDualModule hC Eₖ) hC

local instance : FiniteDimensional ℂ (restrictCompact r E).V := inferInstanceAs (FiniteDimensional ℂ E.V)
local instance : FiniteDimensional ℂ ((restrictLieFunctor H.incl ip hp).obj E).V := inferInstanceAs (FiniteDimensional ℂ E.V)

variable (μ : tensorRight E hC ⟶ 𝟭 (Representations.{u} P))
  (ν : tensorRight (restrictCompact r E) hB ⟶ 𝟭 (Representations.{u} Q))
  (hres : ∀ X : Representations.{u} P,
    (restrictCompactTensorIso r hC hB E).hom.app X ≫
      ν.app ((restrictCompactFunctor r).obj X) = (restrictCompactFunctor r).map (μ.app X))

local notation "muT" => transposeTensorEvaluation hC E μ
local notation "nuT" => transposeTensorEvaluation hB E₀ ν

include hres in
set_option maxHeartbeats 1150000 in
/-- The compact derived restriction square transports any finite coefficient
evaluation that commutes with compact restriction. -/
theorem zuckermanDerivedLieRestriction_tensorEvaluation
    (Y : Representations.{u} Q) (I : CategoryTheory.InjectiveResolution Y) (n : ℕ) :
    (L).map ((muT).app ((Γ n).obj Y)) ≫ (e).hom.app ((Γ n).obj Y) ≫
      (Gₖ).map ((Θ n).hom.app Y) ≫
      (zuckermanDerivedTensorDualIsoObj s hC hB Eₖ hP₀ hQ₀ ((L₀).obj Y)
        (zuckermanLieRestrictionResolution H hQ hq iq dq Y I) n).hom =
    (Θ n).hom.app Y ≫ (Γₖ n).map ((L₀).map ((nuT).app Y) ≫ (k).hom.app Y) := by
  let Γ₁ := Γ n
  let Γ₂ := Γₖ n
  let a := (nuT).app Y
  let m := (muT).app (Γ₁.obj Y)
  let p := (zuckermanDerivedTensorDualIsoObj r hC hB E hP hQ Y I n).hom
  let q := (zuckermanDerivedTensorDualIsoObj s hC hB Eₖ hP₀ hQ₀ ((L₀).obj Y)
    (zuckermanLieRestrictionResolution H hQ hq iq dq Y I) n).hom
  let c := (Θ n).hom
  let f := zuckermanFunctor (Q := Q) hP r.coordinate.toCoalgHom.toLinearMap
  let G := tensorRight (finiteDualModule hC E) hC
  let G₀ := tensorRight (finiteDualModule hB E₀) hB
  let η := zuckermanTensorDualIso r hC hB E hP
  letI := enoughInjectives hQ
  letI : G₀.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (tensorDualAdjunction hB E₀)
  have hu (W : Representations.{u} Q) :
      (muT).app (f.obj W) ≫ η.hom.app W = f.map ((nuT).app W) :=
    rightAdjointProjection_transpose (restrictCompactZuckermanAdjunction r hP)
      (tensorDualAdjunction hC E) (tensorDualAdjunction hB E₀)
      (restrictCompactTensorIso r hC hB E) μ ν hres W
  have h₀ : m ≫ p = Γ₁.map a :=
    RightDerived.projectionIsoObj_app_compatibility f G G₀ η n muT nuT hu I
  have h₁ : (e).hom.app (Γ₁.obj Y) ≫ (Gₖ).map (c.app Y) ≫ q =
      (L).map p ≫ c.app _ ≫ Γ₂.map ((k).hom.app Y) :=
    (zuckermanDerivedLieRestrictionTensor_square H r s hrs hC hB hP hQ hp hq ip iq
      dp dq hP₀ E hQ₀ Y I n).symm
  have h₂ : (L).map m ≫ (L).map p = (L).map (Γ₁.map a) :=
    ((L).map_comp m p).symm.trans (congrArg (L).map h₀)
  have h₃ : (L).map (Γ₁.map a) ≫ c.app _ = c.app Y ≫ Γ₂.map ((L₀).map a) := c.naturality a
  change (L).map m ≫ (e).hom.app (Γ₁.obj Y) ≫ (Gₖ).map (c.app Y) ≫ q =
    c.app Y ≫ Γ₂.map ((L₀).map a ≫ (k).hom.app Y)
  rw [h₁, reassoc_of% h₂, reassoc_of% h₃, Γ₂.map_comp]

end ClassicalFPP.RationalInduction
