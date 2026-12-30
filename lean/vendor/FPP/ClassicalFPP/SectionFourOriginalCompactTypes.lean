import ClassicalFPP.SectionFourOriginalNoncompactTrace
import ClassicalFPP.SectionFourPieriOccurrence

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators

set_option maxHeartbeats 500000
set_option maxRecDepth 2048
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "P" => originalSymplecticCartanPair n
local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "K" => (P).k
local notation "h" => originalNativeCompactCartan n
local notation "D" => originalNativeCompactWeightData n
local notation "F" => originalNativeCompactLieEquiv n
local notation "ζ" => originalNativeCompactCartanCoordinates n

/-- The original compact tangent identification supplied by the
faithful inclusion and its proved compact image. -/
def originalCompactTangentEquiv : K ≃ₗ⁅ℂ⁆ AlgebraicGroupLieAlgebra ℂ A :=
  (LieEquiv.ofEq (P).k (P).inclusion.range
    (congrArg SetLike.coe (P).range_eq_fixed.symm)).trans
      (LieEquiv.ofInjective (P).inclusion (P).injective_inclusion).symm

theorem originalCompactTangentEquiv_inclusion (Y : K) :
    (P).inclusion (originalCompactTangentEquiv n Y) = Y.val :=
  congrArg Subtype.val
    ((LieEquiv.ofInjective (P).inclusion (P).injective_inclusion).apply_symm_apply _)

/-- The differentiated action of the original rational representation,
expressed in its native general linear coordinates. -/
def originalCompactMatrixAction {V : Type*} [AddCommGroup V] [Module ℂ V]
    (d : RationalRepresentation A₀ V) :
    Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V :=
  letI := d
  (RationalComodule.lieAction (B := A) V).comp
    (((F).symm.trans (originalCompactTangentEquiv n)).toLieHom)

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "Q" => originalContentParabolic n μ hμ hc

/-- Ordinary dominance gives precisely the compact dominance needed
in the supplied Theorem 2.3. -/
theorem originalCompactDominant_of_antitone_anyParabolic
    {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    {Q' : ProperThetaStableParabolic (P) B}
    (C : BottomLayerCartan (D) Q') (ν : Fin n → ℤ) (hν : Antitone ν) :
    C.compactDominant (originalNativeCompactWeight n (fun i ↦ (ν i : ℂ))) := by
  have hcast : (fun i : Fin n ↦ (ν i : ℂ)) = (fun i : Fin n ↦ ((ν i : ℝ) : ℂ)) := by
    ext i
    norm_cast
  rw [hcast]
  refine ⟨?_, ?_⟩
  · intro T Y hT
    exact originalNativeCompactWeight_real n (fun i ↦ (ν i : ℝ)) T Y hT
  · intro α hα
    have hij := (originalNativeCompactPositiveElement_positive_iff n α).mp hα
    have hweight (i : Fin n) :
        originalNativeCompactWeight n (fun j ↦ ((ν j : ℝ) : ℂ)) (originalNativeCompactCartanBasis n i) =
          ((ν i : ℝ) : ℂ) :=
      congrFun (originalNativeCompactWeight_coordinates n (fun j ↦ ((ν j : ℝ) : ℂ))) i
    change 0 ≤ ((originalNativeCompactWeight n (fun i ↦ ((ν i : ℝ) : ℂ)))
      (originalNativeCompactCoroot n α)).re
    rw [originalNativeCompactCoroot_basis, map_sub, hweight, hweight]
    change (0 : ℝ) ≤ (ν (originalNativeCompactRootPair n α).val.1 : ℝ) -
      (ν (originalNativeCompactRootPair n α).val.2 : ℝ)
    exact sub_nonneg.mpr (by exact_mod_cast hν hij.le)

/-- The original signed-content specialization. -/
theorem originalCompactDominant_of_antitone
    (C : BottomLayerCartan (D) (Q)) (ν : Fin n → ℤ) (hν : Antitone ν) :
    C.compactDominant (originalNativeCompactWeight n (fun i ↦ (ν i : ℂ))) :=
  originalCompactDominant_of_antitone_anyParabolic n C ν hν

end ClassicalFPP.SectionFour
