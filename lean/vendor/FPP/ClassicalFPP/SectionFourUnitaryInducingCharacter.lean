import ClassicalFPP.SectionFourUnitaryInductionTranslation
import ClassicalFPP.SectionFourCharacterTwistForms

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

universe u

variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
  {B D : Type u} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

/-- Trace is unchanged by the actual change to the maximally split basis. -/
theorem unitarySplitBasis_trace (s : Matrix.GeneralLinearGroup (Fin (p + q)) ℂ)
    (T : UnitaryMatrixLie p q) :
    ((s⁻¹ : UnitaryMatrixLie p q) * T * (s : UnitaryMatrixLie p q)).trace = T.trace := by
  rw [Matrix.trace_mul_cycle, show (s : UnitaryMatrixLie p q) *
    (s⁻¹ : UnitaryMatrixLie p q) = 1 from
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp s.isUnit), one_mul]

/-- The actual diagonal coordinate of the compact split Cartan. -/
def unitaryInducingCartanCoordinate (Q : C.BlockInductionCoordinates d B D)
    (k : D →ₐ[ℂ] ℂ) (i : Fin (p + q)) : ℂ :=
  k ((Q.cartanRestriction.comp Q.restriction) (C.splitCompactMatrix Q.splitBasis i i))

/-- The angular character contributed by an integral determinant translation. -/
def unitaryCompactTranslationCharacter (Q : C.BlockInductionCoordinates d B D)
    (a : ℤ) (k : D →ₐ[ℂ] ℂ) : ℂ :=
  ∏ i, unitaryInducingCartanCoordinate Q k i ^
    (unitarySplitCharacterMultiplicity (Q.order i) * a)

/-- Full compact characters multiply, with no loss of the integer exponents. -/
theorem unitaryTranslatedCompactCharacter (Q : C.BlockInductionCoordinates d B D)
    (a : ℤ) (k : D →ₐ[ℂ] ℂ) (w : Fin (p + q) → ℤ)
    (hnz : ∀ i, unitaryInducingCartanCoordinate Q k i ≠ 0) :
    (∏ i, unitaryInducingCartanCoordinate Q k i ^
        translatedUnitaryCompactExponent Q.order w a i) =
      unitaryCompactTranslationCharacter Q a k *
        ∏ i, unitaryInducingCartanCoordinate Q k i ^ w i := by
  unfold translatedUnitaryCompactExponent unitaryCompactTranslationCharacter
  calc
    (∏ i, unitaryInducingCartanCoordinate Q k i ^
        (w i + unitarySplitCharacterMultiplicity (Q.order i) * a)) =
      ∏ i, (unitaryInducingCartanCoordinate Q k i ^ w i *
        unitaryInducingCartanCoordinate Q k i ^
          (unitarySplitCharacterMultiplicity (Q.order i) * a)) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [zpow_add₀ (hnz i)]
    _ = _ := by rw [Finset.prod_mul_distrib, mul_comm]

/-- Twisting the actual one-dimensional Borel module gives the full translated
inducing character. The hypotheses compare the group character and its trace
differential; no infinitesimal-character uniqueness assertion is used. -/
theorem translateUnitaryInduction_hasInducingCharacter
    (Q : C.BlockInductionCoordinates d B D) (a : ℤ)
    (W : Representations.{u} Q.borelPair) (hW : Q.HasInducingCharacter W)
    (χ : PairCharacter Q.borelPair)
    (htrace : ∀ X : Q.borel, χ.differential X = (a : ℂ) * (C.lie (X : g)).trace)
    (hcharacter : ∀ k : D →ₐ[ℂ] ℂ, k (χ.value : D) = unitaryCompactTranslationCharacter Q a k)
    (hnz : ∀ (k : D →ₐ[ℂ] ℂ) i, unitaryInducingCartanCoordinate Q k i ≠ 0) :
    (translateUnitaryInductionCoordinates Q a).HasInducingCharacter (pairCharacterTwist χ W) := by
  refine ⟨hW.1, ?_, ?_⟩
  · intro X v
    let T : UnitaryMatrixLie p q :=
      (Q.splitBasis⁻¹ : UnitaryMatrixLie p q) * C.lie (X : g) *
        (Q.splitBasis : UnitaryMatrixLie p q)
    have hold := hW.2.1 X v
    change W.action X v = unitaryInducingDifferential (d := d) Q.order T • v at hold
    change (pairCharacterTwist χ W).action X v =
      unitaryInducingDifferential (d := translateUnitaryDatum d a) Q.order T • v
    rw [pairCharacterTwist_action, hold, htrace,
      ← unitarySplitBasis_trace Q.splitBasis (C.lie (X : g))]
    change unitaryInducingDifferential (d := d) Q.order T • v + ((a : ℂ) * T.trace) • v = _
    rw [← add_smul, translateUnitaryDatum_inducingDifferential]
  · obtain ⟨w, hw, hpoint⟩ := hW.2.2
    refine ⟨translatedUnitaryCompactExponent Q.order w a,
      translateUnitaryDatum_compactExponents Q.order w hw a, ?_⟩
    intro k v
    change atPoint k (pairCharacterTwist χ W).coaction v =
      (∏ i, unitaryInducingCartanCoordinate Q k i ^
        translatedUnitaryCompactExponent Q.order w a i) • v
    have hp := hpoint k v
    change atPoint k W.coaction v =
      (∏ i, unitaryInducingCartanCoordinate Q k i ^ w i) • v at hp
    rw [pairCharacterTwist_atPoint, hp, hcharacter, smul_smul,
      unitaryTranslatedCompactCharacter Q a k w (hnz k)]

end ClassicalFPP.SectionFour
