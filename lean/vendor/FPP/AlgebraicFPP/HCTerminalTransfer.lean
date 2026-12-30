import AlgebraicFPP.HCBottomLayerApplications
import AlgebraicFPP.Symplectic.Form
import ClassicalFPP.SectionThreeTerminalTransfer

/-! Unitary Levi factors and the terminal chains in Section 3. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

universe u w
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  [R : P.pairCoordinates.Presentation]
  {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]

namespace UnitarySignatureContext

variable {A g : Type u} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P' : GKCoordinates (ℂ ⊗[ℝ] A) g} [P'.Presentation] {p q : ℕ} (F : UnitarySignatureContext P' p q)
  {C : BottomLayerCartan D Q} {X : HC.{u} R.pair} (I : BottomLayerInput C X)
  (h23 : Theorem23Statement P) (b : (I.selectedLevi h23).LeviForm)

/-- First-level positivity excludes each unitary directional witness
whose two types are identified inside the selected Levi module. -/
theorem no_directional_witness_of_theorem23
    (d : UnitaryBlockDatum p q) (H : (F.representation d).InvariantHermitianForm F.conjugation)
    (HX : InvariantHermitianForm (P := P) R X) (hHX : HX.Nondegenerate) (hb : b.toForm.Nondegenerate)
    (hpos : F.PositiveOn d H d.lowestWeight) (hXpos : HX.PositiveOnFirstNoncompactLevel D)
    (ε : UnitaryDirection) (i : Fin p) (j : Fin q)
    (restriction : F.DirectionalWitness d H ε i j → ∀ hμ hτ,
      LeviFactorRestriction I h23 b H.toForm (F.weightSpace d d.lowestWeight hμ)
        (F.weightSpace d (d.lowestWeight.shift ε i j) hτ)) :
    ¬ F.DirectionalWitness d H ε i j := by
  intro hw
  obtain ⟨hτ, v, hv, hnegative⟩ := hw.1
  obtain ⟨hμ, hocc, hpositive⟩ := hpos
  let U := F.weightSpace d d.lowestWeight hμ
  let _ : Nontrivial U := (F.compactType d.lowestWeight hμ).isotypic_nontrivial_of_occurs
    (F.representation d).coaction hocc
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  have hu0 : u.val ≠ 0 := fun hz ↦ hu (Subtype.ext hz)
  obtain ⟨_, _, w, hwmem, _, hwneg⟩ := (restriction hw hμ hτ).first_level_indefinite
    HX hHX hb u ⟨v, hv⟩ (hpositive u.val u.property hu0) hnegative
  have hw0 : w ≠ 0 := by
    intro hz
    subst w
    simp at hwneg
  exact lt_asymm (hXpos w hwmem hw0) hwneg

/-- The signed step bound used in Lemma 3.5, from Theorems 3.1 and 2.3
and the identifications of the indicated types in the selected Levi. -/
theorem spectral_steps_le_one_of_theorem23
    (M : UnitaryMatrixCoordinates F) (hM : M.IsStandard)
    (h31 : StandardUnitaryTheorem31Statement (p := p) (q := q) P')
    (d : UnitaryBlockDatum p q) (H : (F.representation d).InvariantHermitianForm F.conjugation)
    (hd : d.IsValid) (hchain : d.IsFundamental) (hH : H.toForm.Nondegenerate)
    (HX : InvariantHermitianForm (P := P) R X) (hHX : HX.Nondegenerate) (hb : b.toForm.Nondegenerate)
    (hpos : F.PositiveOn d H d.lowestWeight) (hXpos : HX.PositiveOnFirstNoncompactLevel D)
    (restriction : ∀ ε i j, F.DirectionalWitness d H ε i j → ∀ hμ hτ,
      LeviFactorRestriction I h23 b H.toForm (F.weightSpace d d.lowestWeight hμ)
        (F.weightSpace d (d.lowestWeight.shift ε i j) hτ))
    {n : ℕ} (s : Fin (n + 1) → ℝ) (hs : Monotone s)
    (hspectrum : ∀ x, x ∈ d.spectrum ↔ ∃ i, s i = x) :
    ∀ i : Fin n, |s i.succ - s i.castSucc| ≤ 1 :=
  F.spectral_steps_le_one_of_no_directional_witness (h31 F M hM).1
    d H hd hchain hH (hM.2.2 d hd).1 hpos
    (fun ε i j ↦ no_directional_witness_of_theorem23 F I h23 b d H HX hHX hb hpos hXpos
      ε i j (restriction ε i j)) s hs hspectrum

end UnitarySignatureContext

namespace SectionThree

variable {C : BottomLayerCartan D Q} {X : HC.{u} R.pair}
  (I : BottomLayerInput C X) (h23 : Theorem23Statement P)

/-- A fundamental unitary chain in the chosen Levi, with a sorted
enumeration of its signed spectrum and the transfer hypotheses of
Lemma 3.5. Different chains can have different unitary signatures. -/
structure TerminalUnitaryChain (b : (I.selectedLevi h23).LeviForm)
    {n : ℕ} (s : Fin (n + 1) → ℝ) where
  coord : Type u
  [commRing : CommRing coord]
  [hopf : HopfAlgebra ℝ coord]
  lie : Type u
  [lieRing : LieRing lie]
  [lieAlgebra : LieAlgebra ℂ lie]
  pair : GKCoordinates (ℂ ⊗[ℝ] coord) lie
  [presentation : pair.Presentation]
  p : ℕ
  q : ℕ
  context : UnitarySignatureContext pair p q
  coordinates : UnitaryMatrixCoordinates context
  standard : coordinates.IsStandard
  theorems : StandardUnitaryTheorem31Statement (p := p) (q := q) pair
  datum : UnitaryBlockDatum p q
  valid : datum.IsValid
  fundamental : datum.IsFundamental
  form : (context.representation datum).InvariantHermitianForm context.conjugation
  nondegenerate : form.toForm.Nondegenerate
  positive : context.PositiveOn datum form datum.lowestWeight
  sorted : Monotone s
  spectrum : ∀ x, x ∈ datum.spectrum ↔ ∃ i, s i = x
  restriction : ∀ ε i j, context.DirectionalWitness datum form ε i j → ∀ hμ hτ,
    LeviFactorRestriction I h23 b form.toForm (context.weightSpace datum datum.lowestWeight hμ)
      (context.weightSpace datum (datum.lowestWeight.shift ε i j) hτ)

theorem TerminalUnitaryChain.steps_le_one {b : (I.selectedLevi h23).LeviForm} {n : ℕ}
    {s : Fin (n + 1) → ℝ} (T : TerminalUnitaryChain I h23 b s)
    (HX : InvariantHermitianForm (P := P) R X) (hHX : HX.Nondegenerate)
    (hb : b.toForm.Nondegenerate) (hXpos : HX.PositiveOnFirstNoncompactLevel D) :
    ∀ i : Fin n, |s i.succ - s i.castSucc| ≤ 1 := by
  let _ := T.commRing
  let _ := T.hopf
  let _ := T.lieRing
  let _ := T.lieAlgebra
  let _ := T.presentation
  exact UnitarySignatureContext.spectral_steps_le_one_of_theorem23 T.context I h23 b T.coordinates T.standard T.theorems
    T.datum T.form T.valid T.fundamental T.nondegenerate HX hHX hb T.positive hXpos
    T.restriction s T.sorted T.spectrum

end SectionThree
end ClassicalFPP.ABPTV
