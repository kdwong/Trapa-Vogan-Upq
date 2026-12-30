import ClassicalFPP.ComplexifiedFixedAlgebra
import ClassicalFPP.SectionFourCompactTangentRange
import ClassicalFPP.SectionFourCompactAdjointBracket
import ClassicalFPP.ClassicalGroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixKilling
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.DerivedCartanInvolution

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (r : ℕ)
local notation "spR" => LieAlgebra.Symplectic.sp (Fin r) ℝ

local instance : IsKilling ℝ spR := isKilling_sp

theorem symplecticNegativeTranspose_involutive :
    Function.Involutive (symplecticNegativeTranspose (ι := Fin r)) := by
  intro X
  apply Subtype.ext
  change -(-X.val.transpose).transpose = X.val
  simp

/-- Negative transpose is a Cartan involution for the original real
symplectic matrix algebra, in every rank. -/
theorem symplecticNegativeTranspose_isCartan :
    IsCartanInvolution (symplecticNegativeTranspose (ι := Fin r)) := by
  let θ := symplecticNegativeTranspose (ι := Fin r)
  have hp := posDef_derived_cartanForm_of_faithful_matrix θ (spR).incl
    (fun _ _ h ↦ Subtype.ext h) (fun _ ↦ rfl)
  letI : HasCentralRadical ℝ spR := hasCentralRadical_of_posDef_derived_cartanForm θ hp
  exact isCartanInvolution_of_posDef_derived θ (symplecticNegativeTranspose_involutive r) hp

/-- The actual compact tangent inclusion has the complete fixed-subalgebra
image in the original real symplectic complexification. -/
theorem compactOriginalTangentInclusion_range :
    (compactOriginalTangentInclusion r).range =
      complexifiedLieSubalgebra (fixedLieSubalgebra
        (symplecticNegativeTranspose (ι := Fin r))) := by
  let θ := symplecticNegativeTranspose (ι := Fin r)
  let e := symplecticComplexification (I := Fin r)
  have ht (X : ℂ ⊗[ℝ] spR) :
      (e (complexificationLieEquiv θ X)).val = -(e X).val.transpose :=
    symplecticComplexification_theta θ (fun _ ↦ rfl) X
  have hi (Z) : e (compactOriginalTangentInclusion r Z) =
      compactDefiningSymplecticLieHom r Z := by
    change e (e.symm (compactDefiningSymplecticLieHom r Z)) = _
    exact e.apply_symm_apply _
  ext X
  rw [complexified_fixed_iff θ (symplecticNegativeTranspose_involutive r)]
  constructor
  · rintro ⟨Z, rfl⟩
    apply e.injective
    apply Subtype.ext
    change (e (complexificationLieEquiv θ (compactOriginalTangentInclusion r Z))).val =
      (e (compactOriginalTangentInclusion r Z)).val
    rw [ht, hi]
    exact compactDefiningSymplecticLieHom_fixed r Z
  · intro hX
    have hH : -(e X).val.transpose = (e X).val := by rw [← ht, hX]
    obtain ⟨Z, hZ⟩ := (compactDefiningSymplecticLieHom_mem_range_iff r (e X)).mpr hH
    refine ⟨Z, ?_⟩
    apply e.injective
    change e (compactOriginalTangentInclusion r Z) = e X
    rw [hi]
    exact hZ

/-- The original real symplectic Cartan pair, with its constructed compact
coordinate algebra, faithful inclusion and original rational adjoint action. -/
def originalSymplecticCartanPair : CartanPair (compactSymplecticCoordinateAlgebra r) spR where
  theta := symplecticNegativeTranspose
  isCartan := symplecticNegativeTranspose_isCartan r
  inclusion := compactOriginalTangentInclusion r
  injective_inclusion := compactOriginalTangentInclusion_injective r
  range_eq_fixed := compactOriginalTangentInclusion_range r
  adjoint := compactOriginalAdjoint r
  adjoint_bracket := compactOriginalAdjoint_bracket r
  adjoint_differential := compactOriginalAdjoint_differential r

end ClassicalFPP.SectionFour
