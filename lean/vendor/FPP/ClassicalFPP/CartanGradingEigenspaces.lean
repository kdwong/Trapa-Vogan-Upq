import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootTriangularDecomposition
import Mathlib.Algebra.Lie.Weights.Killing

/-! The eigenspaces of a Cartan grading are the corresponding sums
of the existing adjoint root spaces. -/

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace ClassicalFPP

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [IsKilling ℂ g] (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]

theorem cartanGrading_eigenspace_eq_rootSum (H : h) (z : ℂ) :
    (LieAlgebra.ad ℂ g H.val).eigenspace z =
      ⨆ alpha : {alpha : Module.Dual ℂ h // alpha H = z},
        (rootSpace h (alpha.1 : h → ℂ)).toSubmodule := by
  let V (t : ℂ) := ⨆ alpha : {alpha : Module.Dual ℂ h // alpha H = t},
    (rootSpace h (alpha.1 : h → ℂ)).toSubmodule
  have hle (t : ℂ) : V t ≤ (LieAlgebra.ad ℂ g H.val).eigenspace t := by
    refine iSup_le fun alpha X hX ↦ Module.End.mem_eigenspace_iff.mpr ?_
    change ⁅H.val, X⁆ = t • X
    exact (IsKilling.lie_eq_smul_of_mem_rootSpace hX H).trans
      (congrArg (fun c : ℂ ↦ c • X) alpha.property)
  have htop : ⨆ t, V t = ⊤ := by
    apply top_unique
    have he := congrArg LieSubmodule.toSubmodule
      (LieModule.iSup_genWeightSpace_eq_top' ℂ h g)
    simp only [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule] at he
    rw [← he]
    refine iSup_le fun alpha ↦ ?_
    exact (le_iSup (fun beta : {beta : Module.Dual ℂ h // beta H = alpha H} ↦
      (rootSpace h (beta.1 : h → ℂ)).toSubmodule) ⟨alpha.toLinear, rfl⟩).trans
        (le_iSup V (alpha H))
  exact (congrFun
    (((LieAlgebra.ad ℂ g H.val).eigenspaces_iSupIndep.le_iff_eq_of_iSup_eq_top
      htop).mp hle) z).symm

theorem cartanGrading_positive_eigenspace_le (H : h) (z : ℂ) (hz : 0 < z.re) :
    (LieAlgebra.ad ℂ g H.val).eigenspace z ≤ (positiveRootSubalgebra h H).toSubmodule := by
  rw [cartanGrading_eigenspace_eq_rootSum h H z]
  simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun alpha ↦ le_iSup_of_le alpha.1 ?_
  exact le_iSup_of_le (alpha.property.symm ▸ hz) le_rfl

theorem cartanGrading_nonnegative_eigenspace_le (H : h) (z : ℂ) (hz : 0 ≤ z.re) :
    (LieAlgebra.ad ℂ g H.val).eigenspace z ≤ (nonnegativeRootSubalgebra h H).toSubmodule := by
  rw [cartanGrading_eigenspace_eq_rootSum h H z]
  simp only [nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun alpha ↦ le_iSup_of_le alpha.1 ?_
  exact le_iSup_of_le (alpha.property.symm ▸ hz) le_rfl

end ClassicalFPP
