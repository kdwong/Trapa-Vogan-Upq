import ClassicalFPP.CompactRationality
import ClassicalFPP.SectionFourOriginalCompactRealPoints
import ClassicalFPP.SectionFourCompactCoordinateEvaluation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticOrthogonalComplexAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedCompactness
import LanglandsLean.AlgebraicGeometry.RealPointsLinearRepresentation

/-! Rationality for the original compact group of the real symplectic pair. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Matrix Scheme WithConv
open ClassicalFPP.RationalComodule TauCeti.GeneralLinear
open Langlands.AlgebraicGeometry Langlands.RealCoveringGroups Langlands.ClassicalAndExceptionalGroups
open scoped TensorProduct Manifold ContDiff CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace ClassicalFPP.SectionFour

variable (n : ℕ)

local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "X" => Spec (CommRingCat.of A₀)
local notation "K" => points ℝ X ℝ
local notation "M" => Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ
local notation "J" => Matrix.J (Fin n) ℝ
local notation "Kₘ" => ↥(symplecticOrthogonalSubgroup (Fin n))
local notation "χ" => Spec.mapMulEquiv (R := ℝ) (S := A₀) (T := ℝ)

private local instance : TopologicalSpace K := realPointsTopology X
private local instance : T2Space K := realPoints_t2Space X

private theorem matrixCompact : CompactSpace Kₘ := by
  let f : Kₘ → M := fun k ↦ k.val.val
  have hf : Topology.IsEmbedding f := Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have hR : Set.range f =
      (Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ : Set M) ∩ {g | gᵀ * J * g = J} := by
    ext g
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k.property, SymplecticGroup.mem_iff'.mp k.val.property⟩
    · rintro ⟨ho, hs⟩
      exact ⟨⟨⟨g, SymplecticGroup.mem_iff'.mpr hs⟩, ho⟩, rfl⟩
  apply isCompact_univ_iff.mp
  apply hf.isCompact_iff.mpr
  rw [Set.image_univ, hR]
  exact (isCompact_orthogonalGroup_matrix _).inter_right
    (isClosed_eq ((continuous_id.matrix_transpose.mul continuous_const).mul continuous_id)
      continuous_const)

private def matrixPoint (k : Kₘ) : K :=
  χ (toConv (compactCoordinateEval n k.val.val k.val.property
    ((Matrix.mem_orthogonalGroup_iff' _ _).mp k.property)))

private theorem matrixPoint_matrix (k : Kₘ) :
    (compactSymplecticGenericMatrix n).map ((χ).symm (matrixPoint n k)).ofConv = k.val.val := by
  rw [show (χ).symm (matrixPoint n k) = toConv (compactCoordinateEval n k.val.val k.val.property
    ((Matrix.mem_orthogonalGroup_iff' _ _).mp k.property)) from (χ).symm_apply_apply _]
  exact compactCoordinateEval_matrix n k.val.val k.val.property
    ((Matrix.mem_orthogonalGroup_iff' _ _).mp k.property)

private theorem matrixPoint_bijective : Function.Bijective (matrixPoint n) := by
  constructor
  · intro g h hg
    apply Subtype.ext
    apply Subtype.ext
    rw [← matrixPoint_matrix n g, ← matrixPoint_matrix n h, hg]
  · intro p
    let ev := ((χ).symm p).ofConv
    let g := (compactSymplecticGenericMatrix n).map ev
    have hs : g ∈ Matrix.symplecticGroup (Fin n) ℝ :=
      SymplecticGroup.map_mem
        (SymplecticGroup.mem_iff'.mpr (compactSymplecticGenericMatrix_symplectic n)) ev
    have ho : g ∈ Matrix.orthogonalGroup (Fin n ⊕ Fin n) ℝ := by
      apply (Matrix.mem_orthogonalGroup_iff' _ _).mpr
      have h := congrArg (fun Y ↦ Matrix.map Y ev) (compactSymplecticGenericMatrix_orthogonal n)
      simpa only [Matrix.map_mul, Matrix.transpose_map, map_one, map_zero, Matrix.map_one] using h
    let k : Kₘ := ⟨⟨g, hs⟩, ho⟩
    refine ⟨k, (χ).symm.injective (WithConv.ext ?_)⟩
    exact compactSymplecticCoordinate_ext n (matrixPoint_matrix n k)

private theorem continuous_matrixPoint : Continuous (matrixPoint n) := by
  let E := toSymplecticBlocks n ℝ
  let F (k : Kₘ) := compactCoordinateFullUnit n k.val.val k.val.property
  have hv (k : Kₘ) : (F k).val = E.symm k.val.val := rfl
  have hinv (k : Kₘ) : ((F k)⁻¹).val = (F k).val.transpose := by
    have ho : (F k).val.transpose * (F k).val = 1 := by
      apply E.injective
      rw [map_mul, map_one, show E (F k).val.transpose = (E (F k).val).transpose from
        (Matrix.transpose_reindex _ _ _).symm, compactCoordinateFullUnit_blocks]
      exact (Matrix.mem_orthogonalGroup_iff' _ _).mp k.property
    calc
      _ = 1 * ((F k)⁻¹).val := (Matrix.one_mul _).symm
      _ = ((F k).val.transpose * (F k).val) * ((F k)⁻¹).val := by rw [ho]
      _ = _ := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have hc : Continuous (fun k ↦ (F k).val) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun k : Kₘ ↦ k.val.val (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))
    exact (continuous_apply _).comp ((continuous_apply _).comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have hF : Continuous F := Units.continuous_iff.mpr
    ⟨hc, hc.matrix_transpose.congr fun k ↦ (hinv k).symm⟩
  apply (continuous_realPoints_iff X _).mpr
  intro a
  let b := (Scheme.ΓSpecIso (.of A₀)).hom a
  obtain ⟨u, hu⟩ := CommHopfAlgCat.mkQuotient_surjective _
    (compactSymplecticHopfIdeal n) b
  refine ((continuous_generalLinear_coordinate_eval (n + n) u).comp hF).congr fun k ↦ ?_
  have he := spec_coordinate_eq_evaluation A₀ (matrixPoint n k) b
  rw [show (Scheme.ΓSpecIso (.of A₀)).inv b = a from
    (Scheme.ΓSpecIso (.of A₀)).commRingCatIsoToRingEquiv.symm_apply_apply a] at he
  rw [← he]
  change ((pointsMulEquiv (R := ℝ) (n + n)).symm (F k)).ofConv u =
    ((χ).symm (matrixPoint n k)).ofConv b
  rw [show (χ).symm (matrixPoint n k) = toConv (compactCoordinateEval n k.val.val k.val.property
    ((Matrix.mem_orthogonalGroup_iff' _ _).mp k.property)) from (χ).symm_apply_apply _, ← hu]
  rfl

/-- The real points of the original compact coordinate algebra carry the
ordinary topology of the real orthogonal symplectic matrices. -/
def compactOriginalRealPointHomeomorph : Kₘ ≃ₜ K := by
  let _ := matrixCompact n
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (matrixPoint n) (matrixPoint_bijective n)) (continuous_matrixPoint n)

/-- The original real compact group is compact in its real-points topology. -/
theorem compactSpace_originalCompactRealPoints : CompactSpace K := by
  let _ := matrixCompact n
  exact (compactOriginalRealPointHomeomorph n).compactSpace

/-- Every finite-dimensional smooth representation of the original compact
real points is rational for the original complexified coordinate algebra. -/
theorem compactOriginal_exists_comodule_of_smoothFinite
    {E H V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [ChartedSpace H K] (I : ModelWithCorners ℝ E H)
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V)
    (hV : Module.Finite ℂ V) (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) :
    ∃ d : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) V,
      (pointRepresentation d).comp (CompactRealPoints.pointHom A₀) = ρ := by
  let _ := matrixCompact n
  let _ : CompactSpace K := (compactOriginalRealPointHomeomorph n).compactSpace
  let _ : SecondCountableTopology M :=
    inferInstanceAs (SecondCountableTopology ((Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℝ))
  let _ : SecondCountableTopology (Matrix.symplecticGroup (Fin n) ℝ) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let _ : SecondCountableTopology Kₘ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let _ : SecondCountableTopology K := (compactOriginalRealPointHomeomorph n).symm.secondCountableTopology
  apply CompactRealPoints.exists_comodule_of_smoothFinite A₀ _ I ρ hV hρ
  intro a b hab
  apply compactOriginalRealPoints_separating n
  intro p
  simpa only [CompactRealPoints.pointHom_apply, MulEquiv.symm_apply_apply] using hab (χ (toConv p))

end ClassicalFPP.SectionFour
