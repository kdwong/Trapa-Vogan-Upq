import ClassicalFPP.SectionFourUnitaryDatumTranslation

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped TensorProduct

namespace ClassicalFPP.SectionFour

universe u

variable {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}
  {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
  {B D : Type u} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]

/-- The actual induction coordinates survive a common content translation.
Every pair, inclusion, projection, restriction and split basis is retained. -/
def translateUnitaryInductionCoordinates (Q : C.BlockInductionCoordinates d B D) (a : ℤ) :
    C.BlockInductionCoordinates (translateUnitaryDatum d a) B D where
  order := Q.order
  splitBasis := Q.splitBasis
  orthonormal := Q.orthonormal
  hermitian := Q.hermitian
  support := Q.support
  parabolic := Q.parabolic
  levi := Q.levi
  radical := Q.radical
  borel := Q.borel
  parabolic_entries := Q.parabolic_entries
  levi_entries := Q.levi_entries
  radical_entries := Q.radical_entries
  borel_entries := Q.borel_entries
  levi_le := Q.levi_le
  borel_le := Q.borel_le
  projection := Q.projection
  projection_entries := Q.projection_entries
  restriction := Q.restriction
  restriction_surjective := Q.restriction_surjective
  restriction_kernel := Q.restriction_kernel
  cartanRestriction := Q.cartanRestriction
  cartanRestriction_surjective := Q.cartanRestriction_surjective
  cartanRestriction_kernel := Q.cartanRestriction_kernel
  ambientPair := Q.ambientPair
  parabolicPair := Q.parabolicPair
  leviPair := Q.leviPair
  splitLeviPair := Q.splitLeviPair
  borelPair := Q.borelPair
  ambient_restriction := Q.ambient_restriction
  parabolic_inclusion := Q.parabolic_inclusion
  levi_inclusion := Q.levi_inclusion
  split_restriction := Q.split_restriction
  borel_inclusion := Q.borel_inclusion
  radical_finite := Q.radical_finite
  radicalCoaction := Q.radicalCoaction
  radical_adjoint := Q.radical_adjoint
  radicalAction := Q.radicalAction
  radical_bracket := Q.radical_bracket

/-- The scalar in the normalized Borel inducing differential. -/
def unitaryInducingDifferential (e : Fin (p + q) ≃ d.SplitSlot)
    (T : UnitaryMatrixLie p q) : ℂ :=
  ∑ i, ((d.leviContent (e i).1 + d.splitExponent (e i) + d.splitRho (e i) : ℝ) : ℂ) * T i i

/-- The full normalized differential changes by precisely the scalar trace. -/
theorem translateUnitaryDatum_inducingDifferential (e : Fin (p + q) ≃ d.SplitSlot)
    (a : ℤ) (T : UnitaryMatrixLie p q) :
    unitaryInducingDifferential (d := translateUnitaryDatum d a) e T =
      unitaryInducingDifferential (d := d) e T + (a : ℂ) * T.trace := by
  unfold unitaryInducingDifferential
  simp only [translateUnitaryDatum_inducingCoefficient, Complex.ofReal_add,
    Complex.ofReal_intCast, add_mul, Finset.sum_add_distrib]
  rw [Matrix.trace, Finset.mul_sum]
  rfl

/-- Multiplicity of a compact split coordinate in the determinant character:
two on a paired coordinate, one on the unmatched coordinate, and zero otherwise. -/
def unitarySplitCharacterMultiplicity (i : d.SplitSlot) : ℤ :=
  let b := d.block i.1
  if i.2.val < min b.topSize b.bottomSize then 2
  else if b.topSize ≠ b.bottomSize ∧ i.2.val = min b.topSize b.bottomSize then 1
  else 0

/-- The compact exponent after an integral determinant translation. -/
def translatedUnitaryCompactExponent (e : Fin (p + q) ≃ d.SplitSlot)
    (w : Fin (p + q) → ℤ) (a : ℤ) : Fin (p + q) → ℤ :=
  fun i ↦ w i + unitarySplitCharacterMultiplicity (e i) * a

/-- The complete compact inducing character conditions, with all paired and
unmatched coordinates retained separately. -/
def HasUnitaryCompactExponents (e : Fin (p + q) ≃ d.SplitSlot)
    (w : Fin (p + q) → ℤ) : Prop :=
  ∀ i, let b := d.block (e i).1
    if (e i).2.val < min b.topSize b.bottomSize then (w i : ℝ) = 2 * d.leviContent (e i).1
    else if b.topSize ≠ b.bottomSize ∧ (e i).2.val = min b.topSize b.bottomSize then
      (w i : ℝ) = d.leviContent (e i).1
    else w i = 0

/-- Compact inducing exponents shift by twice the translation on a pair,
and by the translation itself on an unmatched coordinate. -/
theorem translateUnitaryDatum_compactExponents (e : Fin (p + q) ≃ d.SplitSlot)
    (w : Fin (p + q) → ℤ) (hw : HasUnitaryCompactExponents e w) (a : ℤ) :
    HasUnitaryCompactExponents (d := translateUnitaryDatum d a) e
      (translatedUnitaryCompactExponent e w a) := by
  intro i
  have h := hw i
  change (if (e i).2.val < min (d.block (e i).1).topSize (d.block (e i).1).bottomSize then
    (translatedUnitaryCompactExponent e w a i : ℝ) =
      2 * (translateUnitaryDatum d a).leviContent (e i).1
    else if (d.block (e i).1).topSize ≠ (d.block (e i).1).bottomSize ∧
      (e i).2.val = min (d.block (e i).1).topSize (d.block (e i).1).bottomSize then
      (translatedUnitaryCompactExponent e w a i : ℝ) =
        (translateUnitaryDatum d a).leviContent (e i).1
    else translatedUnitaryCompactExponent e w a i = 0)
  dsimp only at h
  dsimp only [translatedUnitaryCompactExponent, unitarySplitCharacterMultiplicity]
  split_ifs at h ⊢ with hp hu
  · simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    rw [translateUnitaryDatum_leviContent]
    linarith
  · simp only [Int.cast_add, Int.cast_one, one_mul]
    rw [translateUnitaryDatum_leviContent]
    linarith
  · simpa only [zero_mul, add_zero] using h

end ClassicalFPP.SectionFour
