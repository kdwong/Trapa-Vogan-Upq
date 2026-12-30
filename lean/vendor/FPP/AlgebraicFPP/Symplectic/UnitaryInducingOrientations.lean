import ClassicalFPP.UnitaryBlockCharacters
import ClassicalFPP.SectionFourUnitaryReversalValidity

/-! Reversing parallelograms preserves the inducing character on every block. -/

noncomputable section
open CategoryTheory ClassicalFPP.SectionFour
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
    {F : UnitarySignatureContext P p q}


namespace UnitaryBlockDatum
variable (d : UnitaryBlockDatum p q)

/-- Change any collection of orientations, leaving the sizes, contents,
split exponents and assignments of the axes unchanged. -/
def orient (s : Fin d.length → Bool) : UnitaryBlockDatum p q :=
  { d with block := fun k ↦ {d.block k with
      shape := if s k then (d.block k).reversed.shape else (d.block k).shape} }

@[simp] theorem orient_none : d.orient (fun _ ↦ false) = d := rfl

theorem orient_one (k : Fin d.length) :
    d.orient (fun j ↦ decide (j = k)) = d.reversed k := by
  unfold orient reversed
  congr 1
  funext j
  by_cases e : j = k
  · simp [e,UnitaryBlock.reversed]
  simp [e]

end UnitaryBlockDatum

namespace UnitaryMatrixCoordinates

/-- Membership in the cohomologically induced principal series before
specifying a lowest compact type. -/
def InInducedSeries (C : UnitaryMatrixCoordinates F) (d : UnitaryBlockDatum p q)
    (X : Representations.{0} P) : Prop :=
  ∃ (B D : Type) (hB : CommRing B) (hD : CommRing D)
    (hBH : @HopfAlgebra ℂ B _ hB.toSemiring) (hDH : @HopfAlgebra ℂ D _ hD.toSemiring),
    letI := hB
    letI := hD
    letI := hBH
    letI := hDH
    ∃ Q : C.BlockInductionCoordinates d B D, Q.Selects X

variable {C : UnitaryMatrixCoordinates F} (d : UnitaryBlockDatum p q)
    (s : Fin d.length → Bool)

/-- The same matrices, ideals, Lie subalgebras and presentations serve
before and after changing the orientations. -/
def BlockInductionCoordinates.forgetOrientations
    {B D : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
    (Q : C.BlockInductionCoordinates (d.orient s) B D) :
    C.BlockInductionCoordinates d B D where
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
  ambientPairPresentation := Q.ambientPairPresentation
  parabolicPairPresentation := Q.parabolicPairPresentation
  leviPairPresentation := Q.leviPairPresentation
  splitLeviPairPresentation := Q.splitLeviPairPresentation
  borelPairPresentation := Q.borelPairPresentation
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

theorem oriented_in_series (h : C.IsStandard) (hd : (d.orient s).IsValid) :
    C.InInducedSeries d (F.representation (d.orient s)) := by
  obtain ⟨B,D,hB,hD,hBH,hDH,Q,hQ⟩ := (h.2.2 _ hd).2.2
  letI := hB
  letI := hD
  letI := hBH
  letI := hDH
  refine ⟨B,D,hB,hD,hBH,hDH,BlockInductionCoordinates.forgetOrientations d s Q,?_⟩
  exact hQ

end UnitaryMatrixCoordinates
end ClassicalFPP
