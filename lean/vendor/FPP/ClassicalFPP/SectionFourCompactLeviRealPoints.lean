import ClassicalFPP.SectionFourCompactLeviLevelCoordinates
import ClassicalFPP.SectionFourCompactLeviPoints
import ClassicalFPP.ComplexPointHom
import ClassicalFPP.ComplexCoordinateConjugation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsLocalChart
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedCompactness
import Mathlib.RingTheory.Etale.Descent

/-! Actual compact real evaluations of every original compact Levi. -/

noncomputable section
open Matrix WithConv Langlands.RealCoveringGroups Langlands.AlgebraicGeometry
open Langlands.ClassicalAndExceptionalGroups TauCeti.GeneralLinear
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical ComplexConjugate

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (n : ℕ) (c : Fin n → ℝ)
local notation "A₀" => compactLeviCoordinateAlgebra n c
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "G" => Matrix.GeneralLinearGroup (Fin (n + n)) ℝ
local notation "K" => originalCompactLeviMatrixGroup n c ℝ
local notation "X" => toSymplecticBlocks n ℝ

private local instance realCoordinateFree : Module.Free ℝ A₀ := Module.Free.of_divisionRing ..
private local instance realCoordinateFlat : Module.Flat ℝ A₀ := Module.Flat.of_free

/-- Smoothness of the original real compact Levi coordinate algebra. -/
theorem compactLeviRealCoordinate_smooth : Algebra.Smooth ℝ A₀ := by
  let P := CompactLeviLevelPolynomial n c
  let C := CompactLeviLevelCoordinateAlgebra n c
  letI : Algebra.Smooth ℂ P := ⟨inferInstance, inferInstance⟩
  letI : Algebra.Smooth P C :=
    Algebra.Smooth.of_isLocalization_Away (compactLeviLevelGenericMatrix n c).det
  letI : Algebra.Smooth ℂ C := Algebra.Smooth.comp ℂ P C
  letI : Algebra.Smooth ℂ A :=
    Algebra.Smooth.of_equiv (compactLeviLevelCoordinateEquiv n c).symm
  exact Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat ℂ

/-- Integrality of the original real coordinate algebra follows from its
integral complexification. -/
theorem compactLeviRealCoordinate_isDomain : IsDomain A₀ := by
  letI := compactLeviComplexCoordinate_isDomain n c
  exact Function.Injective.isDomain
    (Algebra.TensorProduct.includeRight : A₀ →ₐ[ℝ] A)
    (Algebra.TensorProduct.includeRight_injective
      (RingHom.injective (algebraMap ℝ ℂ)))

/-- All actual real points separate the original real regular functions. -/
theorem compactLeviRealPoint_separating (a b : A₀)
    (h : ∀ p : A₀ →ₐ[ℝ] ℝ, p a = p b) : a = b := by
  letI := compactLeviRealCoordinate_smooth n c
  letI := compactLeviRealCoordinate_isDomain n c
  apply sub_eq_zero.mp
  exact eq_zero_of_forall_realAlgHom_of_smooth
    (1 : WithConv (A₀ →ₐ[ℝ] ℝ)).ofConv (a - b)
    (fun p ↦ by rw [map_sub, h p, sub_self])

/-- The original compact matrix group acts through its actual real
coordinate evaluations, followed by complexification. -/
def compactLeviRealPointHom : K →* WithConv (A →ₐ[ℂ] ℂ) :=
  (complexPointHom A₀).comp (compactLeviPointsEquiv n c ℝ).symm.toMonoidHom

/-- The canonical compact real evaluations separate the actual complexified
coordinate algebra. -/
theorem compactLeviRealPointHom_separating :
    SeparatingPointFamily (fun k : K ↦ (compactLeviRealPointHom n c k).ofConv) := by
  apply (complexPointFamily_separating_iff
    (fun k : K ↦ ((compactLeviPointsEquiv n c ℝ).symm k).ofConv)).mpr
  intro a b h
  apply compactLeviRealPoint_separating n c a b
  intro p
  simpa only [MulEquiv.symm_apply_apply] using h (compactLeviPointsEquiv n c ℝ (toConv p))

/-- These evaluations are fixed by the actual real conjugation. -/
theorem compactLeviRealPointHom_fixed (k : K) :
    (CoordinateConjugation.complexification A₀).point (compactLeviRealPointHom n c k) =
      compactLeviRealPointHom n c k := by
  apply WithConv.ext
  apply AlgHom.ext
  intro a
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simpa only [map_add] using congrArg₂ (· + ·) ha hb
  | tmul z a =>
    change conj (complexPoint A₀ _
      ((CoordinateConjugation.complexification A₀).equiv (z ⊗ₜ[ℝ] a))) =
      complexPoint A₀ _ (z ⊗ₜ[ℝ] a)
    simp [CoordinateConjugation.complexification_tmul, complexPoint_tmul]

private theorem continuous_blocks : Continuous (fun g : G ↦ X g.val) := by
  have hv : Continuous (fun g : G ↦ g.val) := Units.continuous_val
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply (finSumFinEquiv j)).comp
    ((continuous_apply (finSumFinEquiv i)).comp hv)

/-- The simultaneous form equations defining the actual matrix group are closed. -/
theorem originalCompactLeviMatrixGroup_isClosed : IsClosed (K : Set G) := by
  have h := continuous_blocks n
  have hs : IsClosed {g : G |
      (X g.val).transpose * Matrix.J (Fin n) ℝ * X g.val = Matrix.J (Fin n) ℝ} :=
    isClosed_eq ((h.matrix_transpose.mul continuous_const).mul h) continuous_const
  have ho : IsClosed {g : G | (X g.val).transpose * X g.val = 1} :=
    isClosed_eq (h.matrix_transpose.mul h) continuous_const
  have hc : IsClosed {g : G |
      X g.val * (ClassicalFPP.SectionSix.weightedRotation c).map (algebraMap ℝ ℝ) =
      (ClassicalFPP.SectionSix.weightedRotation c).map (algebraMap ℝ ℝ) * X g.val} :=
    isClosed_eq (h.mul continuous_const) (continuous_const.mul h)
  convert hs.inter (ho.inter hc) using 1
  ext g
  change g ∈ (compactLeviGeneralLinearPoints n c ℝ).range ↔ _
  rw [compactLeviGeneralLinearPoints_mem_range_iff]
  rw [SymplecticGroup.mem_iff']
  rfl

private theorem orthogonalUnits_compact :
    IsCompact {g : G | g.val ∈ Matrix.orthogonalGroup (Fin (n + n)) ℝ} := by
  let f (M : Matrix.orthogonalGroup (Fin (n + n)) ℝ) : G :=
    ⟨M, (M : Matrix (Fin (n + n)) (Fin (n + n)) ℝ).transpose,
      (Matrix.mem_orthogonalGroup_iff _ _).mp M.property,
      (Matrix.mem_orthogonalGroup_iff' _ _).mp M.property⟩
  have hf : Continuous f :=
    Units.continuous_iff.mpr ⟨continuous_subtype_val, continuous_subtype_val.matrix_transpose⟩
  have hr : Set.range f = {g : G | g.val ∈ Matrix.orthogonalGroup (Fin (n + n)) ℝ} := by
    ext g
    constructor
    · rintro ⟨M, rfl⟩
      exact M.property
    · intro hg
      exact ⟨⟨g.val, hg⟩, Units.ext rfl⟩
  rw [← hr]
  letI : CompactSpace (Matrix.orthogonalGroup (Fin (n + n)) ℝ) :=
    isCompact_iff_compactSpace.mp (isCompact_orthogonalGroup_matrix _)
  exact isCompact_range hf

/-- Compactness in the ordinary topology on original real invertible matrices. -/
theorem compactSpace_originalCompactLeviMatrixGroup : CompactSpace K := by
  apply isCompact_iff_compactSpace.mp
  apply (orthogonalUnits_compact n).of_isClosed_subset
    (originalCompactLeviMatrixGroup_isClosed n c)
  intro g hg
  have ho := ((compactLeviGeneralLinearPoints_mem_range_iff n c ℝ g).mp hg).2.1
  apply (Matrix.mem_orthogonalGroup_iff' _ _).mpr
  apply (X).injective
  have ht : X g.val.transpose = (X g.val).transpose :=
    (Matrix.transpose_reindex _ _ _).symm
  rw [map_mul, ht, map_one]
  exact ho

private theorem realPoint_quotient_evaluation (k : K)
    (a : coordinateHopfAlgebra ℝ (n + n)) :
    ((compactLeviPointsEquiv n c ℝ).symm k).ofConv ((compactLeviQuotient n c).hom a) =
      ((pointsMulEquiv (R := ℝ) (n + n)).symm k.val).ofConv a := by
  have hk := congrArg Subtype.val ((compactLeviPointsEquiv n c ℝ).apply_symm_apply k)
  change compactLeviGeneralLinearPoints n c ℝ
    ((compactLeviPointsEquiv n c ℝ).symm k) = k.val at hk
  have hp := congrArg (pointsMulEquiv (R := ℝ) (n + n)).symm hk
  change (pointsMulEquiv (R := ℝ) (n + n)).symm
    ((pointsMulEquiv (R := ℝ) (n + n)) _) = _ at hp
  rw [MulEquiv.symm_apply_apply] at hp
  exact congrArg (fun p : WithConv (coordinateHopfAlgebra ℝ (n + n) →ₐ[ℝ] ℝ) ↦ p.ofConv a) hp

/-- Every actual real regular function is continuous on this compact matrix group. -/
theorem continuous_compactLeviReal_evaluation (a : A₀) :
    Continuous (fun k : K ↦ ((compactLeviPointsEquiv n c ℝ).symm k).ofConv a) := by
  obtain ⟨b, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective
    (coordinateHopfAlgebra ℝ (n + n)) (compactLeviHopfIdeal n c) a
  exact ((continuous_generalLinear_coordinate_eval (n + n) b).comp continuous_subtype_val).congr
    (fun k ↦ (realPoint_quotient_evaluation n c k b).symm)

/-- Continuity of every complexified regular evaluation in the same topology. -/
theorem continuous_compactLeviRealPointHom_evaluation (a : A) :
    Continuous (fun k : K ↦ (compactLeviRealPointHom n c k).ofConv a) :=
  continuous_complexPointFamily
    (fun k : K ↦ ((compactLeviPointsEquiv n c ℝ).symm k).ofConv)
    (continuous_compactLeviReal_evaluation n c) a

/-- The ordinary topology of the compact matrix group has a countable basis. -/
theorem secondCountableTopology_originalCompactLeviMatrixGroup : SecondCountableTopology K := by
  letI : SecondCountableTopology (Matrix (Fin (n + n)) (Fin (n + n)) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin (n + n) → Fin (n + n) → ℝ))
  letI : SecondCountableTopology
      (Matrix (Fin (n + n)) (Fin (n + n)) ℝ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  letI : SecondCountableTopology G := Units.isEmbedding_embedProduct.secondCountableTopology
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology

namespace OriginalCompactLeviRealPoints

/-- The usual Borel measurable structure on the original compact matrix group. -/
scoped instance compactLeviMatrixMeasurableSpace :
    MeasurableSpace K := borel K

scoped instance compactLeviMatrixBorelSpace : BorelSpace K :=
  ⟨rfl⟩

scoped instance compactLeviMatrixCompactSpace : CompactSpace K :=
  compactSpace_originalCompactLeviMatrixGroup n c

scoped instance compactLeviMatrixSecondCountableTopology : SecondCountableTopology K :=
  secondCountableTopology_originalCompactLeviMatrixGroup n c

end OriginalCompactLeviRealPoints

end ClassicalFPP.SectionFour
