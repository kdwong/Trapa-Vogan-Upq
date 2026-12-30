import ClassicalFPP.SectionFourOriginalContentParabolic
import ClassicalFPP.CompactLeviTangentDimension

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 800000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "P" => originalSymplecticCartanPair n
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "t" => originalNativeCompactCartan n
local notation "hK" => compactCoordinateAlgebraicPointsSeparate n

variable (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
local notation "Q" => originalContentParabolic n μ hμ hc
local notation "B" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n (signedContent μ)

theorem originalContentCartan_mem_compactLeviTangent (T : t) :
    T.val ∈ ((Q).compactLeviTangent hK).toSubmodule := by
  rw [(Q).compactLeviTangent_toSubmodule hK]
  change ((T.val : (P).k) : g) ∈ (originalGradedLevi n (signedContent μ)).toSubmodule
  exact originalFullCartan_le_gradedLevi n (signedContent μ)
    (originalNativeCompactToFullCartan n T).property

/-- Every original compact Cartan element is the actual image of a
tangent vector of the original compact Levi stabilizer. -/
theorem exists_originalContentCartan_tangent (T : t) :
    ∃ D : AlgebraicGroupLieAlgebra ℂ B,
      ((Q).leviPair.inclusion D : g) = ((T.val : (P).k) : g) := by
  have hx := originalContentCartan_mem_compactLeviTangent n μ hμ hc T
  obtain ⟨D, hD⟩ := hx
  refine ⟨D, ?_⟩
  have hcompact := DFunLike.congr_fun ((Q).compactLieAtLeviGroup_inclusion hK) D
  have hlevi := DFunLike.congr_fun (Q).levi_inclusion D
  exact hlevi.trans (hcompact.symm.trans (congrArg Subtype.val hD))

/-- The actual compact Cartan tangent map, obtained by lifting its
original native basis through the compact Levi inclusion. -/
def originalContentCartanTangent : t →ₗ[ℂ] AlgebraicGroupLieAlgebra ℂ B :=
  (originalNativeCompactCartanBasis n).constr ℂ
    (fun i ↦ Classical.choose (exists_originalContentCartan_tangent n μ hμ hc
      (originalNativeCompactCartanBasis n i)))

theorem originalContentCartanTangent_eq (T : t) :
    ((Q).leviPair.inclusion (originalContentCartanTangent n μ hμ hc T) : g) =
      ((T.val : (P).k) : g) := by
  let j : AlgebraicGroupLieAlgebra ℂ B →ₗ[ℂ] g :=
    (Q).l.incl.toLinearMap.comp (Q).leviPair.inclusion.toLinearMap
  let i : t →ₗ[ℂ] g := (P).k.incl.toLinearMap.comp (t).incl.toLinearMap
  have he : j.comp (originalContentCartanTangent n μ hμ hc) = i := by
    apply (originalNativeCompactCartanBasis n).ext
    intro k
    change j (originalContentCartanTangent n μ hμ hc (originalNativeCompactCartanBasis n k)) =
      i (originalNativeCompactCartanBasis n k)
    rw [originalContentCartanTangent, Module.Basis.constr_basis]
    exact Classical.choose_spec (exists_originalContentCartan_tangent n μ hμ hc
      (originalNativeCompactCartanBasis n k))
  exact LinearMap.congr_fun he T

end ClassicalFPP.SectionFour
