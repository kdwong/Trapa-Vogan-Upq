import ClassicalFPP.CartanGradingEigenspaces
import ClassicalFPP.RootGradedLeviProjectionProperties
import Mathlib.Algebra.Lie.Abelian

/-! The existing root-grading projection for any diagonalizable adjoint grading. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

/-- If the eigenspaces span, every generalized eigenspace is an eigenspace. -/
theorem maxGenEigenspace_eq_of_eigenspaces_span
    {V : Type*} [AddCommGroup V] [Module ℂ V] (A : Module.End ℂ V)
    (hA : (⨆ z : ℂ, A.eigenspace z) = ⊤) (z : ℂ) :
    A.maxGenEigenspace z = A.eigenspace z :=
  (congrFun ((A.independent_maxGenEigenspace.le_iff_eq_of_iSup_eq_top hA).mp
    (fun _ ↦ Module.End.eigenspace_le_maxGenEigenspace)) z).symm

/-- For a nilpotent subalgebra containing a diagonalizable grading,
the adjoint eigenspace is the sum of the generalized weight spaces
whose value on that grading is the prescribed eigenvalue. -/
theorem semisimpleAdjoint_eigenspace_eq_rootSum
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    (h : LieSubalgebra ℂ g) [LieRing.IsNilpotent h] (H : h)
    (hA : (⨆ z : ℂ, (LieAlgebra.ad ℂ g H.val).eigenspace z) = ⊤) (z : ℂ) :
    (LieAlgebra.ad ℂ g H.val).eigenspace z =
      ⨆ α : {α : Module.Dual ℂ h // α H = z},
        (rootSpace h (α.val : h → ℂ)).toSubmodule := by
  let A := LieAlgebra.ad ℂ g H.val
  let W (t : ℂ) := ⨆ α : {α : Module.Dual ℂ h // α H = t},
    (rootSpace h (α.val : h → ℂ)).toSubmodule
  have hle (t : ℂ) : W t ≤ A.eigenspace t := by
    refine iSup_le fun α ↦ ?_
    have he := (LieModule.genWeightSpace_le_genWeightSpaceOf g H (α.val : h → ℂ))
    change (rootSpace h (α.val : h → ℂ)).toSubmodule ≤ A.eigenspace t
    rw [← maxGenEigenspace_eq_of_eigenspaces_span A hA t]
    have he' : (rootSpace h (α.val : h → ℂ)).toSubmodule ≤
        A.maxGenEigenspace (α.val H) := he
    simpa only [α.property] using he'
  have ht : (⨆ t : ℂ, W t) = ⊤ := by
    have hs := congrArg LieSubmodule.toSubmodule (LieModule.iSup_genWeightSpace_eq_top' ℂ h g)
    simp only [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule] at hs
    apply top_unique
    rw [← hs]
    refine iSup_le fun α ↦ ?_
    exact (le_iSup (fun β : {β : Module.Dual ℂ h // β H = α H} ↦
      (rootSpace h (β.val : h → ℂ)).toSubmodule) ⟨α.toLinear, rfl⟩).trans
        (le_iSup W (α H))
  exact (congrFun ((A.eigenspaces_iSupIndep.le_iff_eq_of_iSup_eq_top ht).mp hle) z).symm

/-- A real adjoint grading gives the same graded subspaces whether
one uses ordinary eigenspaces or the existing generalized root spaces. -/
theorem semisimpleAdjoint_real_grading_eq
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    (h : LieSubalgebra ℂ g) [LieRing.IsNilpotent h] (H : h)
    (hA : (⨆ z : ℂ, (LieAlgebra.ad ℂ g H.val).eigenspace z) = ⊤)
    (hreal : ∀ z : ℂ, ∀ x : g, x ≠ 0 → ⁅H.val, x⁆ = z • x → z.im = 0)
    (p : ℝ → Prop) :
    (⨆ r : ℝ, ⨆ (_ : p r), (LieAlgebra.ad ℂ g H.val).eigenspace (r : ℂ)) =
      ⨆ α : Module.Dual ℂ h, ⨆ (_ : p (α H).re),
        (rootSpace h (α : h → ℂ)).toSubmodule := by
  apply le_antisymm
  · refine iSup_le fun r ↦ iSup_le fun hr ↦ ?_
    rw [semisimpleAdjoint_eigenspace_eq_rootSum h H hA]
    refine iSup_le fun α ↦ le_iSup_of_le α.val ?_
    exact le_iSup_of_le (by simpa only [α.property, Complex.ofReal_re] using hr) le_rfl
  · refine iSup_le fun α ↦ iSup_le fun hα x hx ↦ ?_
    have he : x ∈ (LieAlgebra.ad ℂ g H.val).eigenspace (α H) := by
      rw [semisimpleAdjoint_eigenspace_eq_rootSum h H hA]
      exact Submodule.mem_iSup_of_mem ⟨α, rfl⟩ hx
    by_cases hx0 : x = 0
    · exact hx0 ▸ zero_mem _
    · have hz := hreal (α H) x hx0 (Module.End.mem_eigenspace_iff.mp he)
      have hc : (((α H).re : ℝ) : ℂ) = α H := Complex.ext rfl (by simpa using hz.symm)
      exact Submodule.mem_iSup_of_mem (α H).re (Submodule.mem_iSup_of_mem hα (hc ▸ he))

end ClassicalFPP
