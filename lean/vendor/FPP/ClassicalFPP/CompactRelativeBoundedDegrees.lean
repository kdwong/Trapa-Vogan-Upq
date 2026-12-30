import ClassicalFPP.CompactPairExterior
import ClassicalFPP.RelativePairCohomology
import Mathlib.LinearAlgebra.ExteriorPower.Basis

noncomputable section

open CategoryTheory Limits TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

universe u

variable {B g ι : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g] [DecidableEq ι]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion) (Y : Representations.{u} P)

local notation "W" => g ⧸ H.toSubmodule
local notation "m" => Module.finrank ℂ (W)
local notation "c" => quotientAdjointComodule H P Q hi hB

private theorem subsingletonExteriorOfGt (n : ℕ) (hn : m < n) :
    Subsingleton (⋀[ℂ]^n (W)) := by
  let _ : FiniteDimensional ℂ (⋀[ℂ]^n (W)) :=
    Module.Finite.of_basis ((Module.finBasis ℂ (W)).exteriorPower n)
  exact (Module.finrank_eq_zero_iff_of_free ℂ (⋀[ℂ]^n (W))).mp (by
    rw [exteriorPower.finrank_eq, Nat.choose_eq_zero_of_lt hn])

private theorem coinvariants_subsingleton {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TauCeti.Comodule ℂ B V] [Subsingleton V] :
    Subsingleton (CompactHecke.RationalCoinvariants (C := B) (V := V)) :=
  (CompactHecke.coinvariantRelations B V).mkQ_surjective.subsingleton

include hinc hder hQ in
set_option maxHeartbeats 300000 in
/-- Compact relative chains vanish above the dimension of the Lie algebra quotient. -/
theorem compactPairRelativeChain_isZero (n : ℕ) (hn : m < n) :
    IsZero ((compactPairRelativeChainComplex H P Q hP hi hB Y).X n) := by
  let _ := rationalChainComodule (c) Y.coaction n
  let _ := subsingletonExteriorOfGt H n hn
  have hz (z : Chains (W) Y.V n) : z = 0 := by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul x v => rw [Subsingleton.elim x (0 : ⋀[ℂ]^n (W)), TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx, hy, add_zero]
  let _ : Subsingleton (Chains (W) Y.V n) := ⟨fun x y ↦ (hz x).trans (hz y).symm⟩
  let QV := CompactHecke.RationalCoinvariants (C := B) (V := Chains (W) Y.V n)
  have h : IsZero (ModuleCat.of ℂ QV) := ModuleCat.isZero_iff_subsingleton.mpr
    (coinvariants_subsingleton (B := B) (V := Chains (W) Y.V n))
  exact h.of_iso (compactPairExteriorEquiv H P Q hP hi hB hinc hder Y hQ n).toModuleIso


/-- Relative cochains vanish above the dimension of the Lie algebra quotient. -/
theorem relativePairCochain_isZero (n : ℕ) (hn : m < n) :
    IsZero ((relativePairCochainComplex H P Q hP hi hB hinc hder Y hQ).X n) := by
  let _ := (relativeExteriorGKModule H P Q hP hi hB hinc hder n).coaction
  let _ := Y.coaction
  let _ := subsingletonExteriorOfGt H n hn
  apply ModuleCat.isZero_iff_subsingleton.mpr
  constructor
  intro x y
  let e := relativePairCochainHomEquiv H P Q hP hi hB hinc hder Y n
  apply e.symm.injective
  apply Hom.ext
  intro z
  have hz : z = 0 := show (show ⋀[ℂ]^n (W) from z) = 0 from Subsingleton.elim _ _
  rw [hz, map_zero, map_zero]

/-- Finite compact multiplicities of the coefficient make each term of the
relative cochain complex finite-dimensional. -/
theorem relativePairCochain_finite
    (hfin : ∀ (T : Type u) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
      (t : TauCeti.Comodule ℂ B T),
      letI := t
      letI := Y.coaction
      Module.Finite ℂ (Hom ℂ B T Y.V))
    (n : ℕ) : FiniteDimensional ℂ ((relativePairCochainComplex H P Q hP hi hB hinc hder Y hQ).X n) := by
  let Z := relativeExteriorGKModule H P Q hP hi hB hinc hder n
  let _ := Z.coaction
  let _ := Y.coaction
  let _ : FiniteDimensional ℂ Z.V := Module.Finite.of_basis ((Module.finBasis ℂ (W)).exteriorPower n)
  let _ : Module.Finite ℂ (Hom ℂ B Z.V Y.V) := hfin Z.V Z.coaction
  let E := relativePairCochainHomEquiv H P Q hP hi hB hinc hder Y n
  change FiniteDimensional ℂ (relativePairCochains H P Q hP hi hB hinc hder Y n)
  exact Module.Finite.of_surjective E.toLinearMap E.surjective

end ClassicalFPP.LieCochain
