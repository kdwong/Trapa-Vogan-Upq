import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootTriangularDecomposition

/-! The zero and positive summands of a root-defined parabolic. -/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra LieModule Langlands.RealCoveringGroups

namespace ClassicalFPP

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  (H : LieSubalgebra ℂ L) [LieRing.IsNilpotent H]

private theorem lie_mem_zeroRealRootSum (H₀ : H) {x y : L}
    (hx : x ∈ ⨆ a : Module.Dual ℂ H,
      ⨆ (_ : (a H₀).re = 0), rootSpace H (a : H → ℂ))
    (hy : y ∈ ⨆ a : Module.Dual ℂ H,
      ⨆ (_ : (a H₀).re = 0), rootSpace H (a : H → ℂ)) :
    ⁅x, y⁆ ∈ ⨆ a : Module.Dual ℂ H,
      ⨆ (_ : (a H₀).re = 0), rootSpace H (a : H → ℂ) := by
  induction hx using LieSubmodule.iSup_induction' with
  | zero => simp
  | add _ _ _ _ hu hv => rw [add_lie]; exact add_mem hu hv
  | mem a x hx =>
    by_cases ha : (a H₀).re = 0
    · have hxr : x ∈ rootSpace H (a : H → ℂ) := by simpa [ha] using hx
      induction hy using LieSubmodule.iSup_induction' with
      | zero => simp
      | add _ _ _ _ hu hv => rw [lie_add]; exact add_mem hu hv
      | mem b y hy =>
        by_cases hb : (b H₀).re = 0
        · have hyr : y ∈ rootSpace H (b : H → ℂ) := by simpa [hb] using hy
          apply LieSubmodule.mem_iSup_of_mem (a + b)
          apply LieSubmodule.mem_iSup_of_mem (by
            simpa only [LinearMap.add_apply, Complex.add_re, ha, hb, add_zero])
          exact LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hxr hyr
        · have hy0 : y = 0 := by simpa [hb] using hy
          simp [hy0]
    · have hx0 : x = 0 := by simpa [ha] using hx
      simp [hx0]

/-- The zero-real-grade root spaces form a Lie subalgebra. -/
def zeroRealRootSubalgebra (H₀ : H) : LieSubalgebra ℂ L where
  toSubmodule := (⨆ a : Module.Dual ℂ H,
    ⨆ (_ : (a H₀).re = 0), rootSpace H (a : H → ℂ)).toSubmodule
  lie_mem' := by
    intro x y hx hy
    exact lie_mem_zeroRealRootSum H H₀ hx hy

theorem zeroRealRootSubalgebra_toSubmodule (H₀ : H) :
    (zeroRealRootSubalgebra H H₀).toSubmodule =
      ⨆ a : Module.Dual ℂ H,
        ⨆ (_ : (a H₀).re = 0),
          (rootSpace H (a : H → ℂ)).toSubmodule := by
  simp only [zeroRealRootSubalgebra, LieSubmodule.iSup_toSubmodule]

/-- The nonnegative root algebra is the sum of its zero and positive
real-grade subalgebras as a complex vector space. -/
theorem nonnegative_eq_zero_sup_positive (H₀ : H) :
    (nonnegativeRootSubalgebra H H₀).toSubmodule =
      (zeroRealRootSubalgebra H H₀).toSubmodule ⊔
        (positiveRootSubalgebra H H₀).toSubmodule := by
  simp only [zeroRealRootSubalgebra_toSubmodule,
    nonnegativeRootSubalgebra, positiveRootSubalgebra,
    LieSubmodule.iSup_toSubmodule]
  apply le_antisymm
  · apply iSup_le
    intro a
    apply iSup_le
    intro ha
    rcases lt_or_eq_of_le ha with hp | hz
    · exact le_sup_of_le_right (le_iSup_of_le a (le_iSup_of_le hp le_rfl))
    · exact le_sup_of_le_left (le_iSup_of_le a (le_iSup_of_le hz.symm le_rfl))
  · apply sup_le
    · exact iSup_le fun a ↦ iSup_le fun ha ↦
        le_iSup_of_le a (le_iSup_of_le (le_of_eq ha.symm) le_rfl)
    · exact iSup_le fun a ↦ iSup_le fun ha ↦
        le_iSup_of_le a (le_iSup_of_le (le_of_lt ha) le_rfl)

/-- The positive-grade subalgebra is stable under brackets with the
nonnegative-grade parabolic. -/
theorem nonnegative_lie_positive (H₀ : H) {x y : L}
    (hx : x ∈ nonnegativeRootSubalgebra H H₀)
    (hy : y ∈ positiveRootSubalgebra H H₀) :
    ⁅x, y⁆ ∈ positiveRootSubalgebra H H₀ := by
  change x ∈ ⨆ a : Module.Dual ℂ H,
    ⨆ (_ : 0 ≤ (a H₀).re), rootSpace H (a : H → ℂ) at hx
  change y ∈ ⨆ a : Module.Dual ℂ H,
    ⨆ (_ : 0 < (a H₀).re), rootSpace H (a : H → ℂ) at hy
  change ⁅x, y⁆ ∈ ⨆ a : Module.Dual ℂ H,
    ⨆ (_ : 0 < (a H₀).re), rootSpace H (a : H → ℂ)
  induction hx using LieSubmodule.iSup_induction' with
  | zero => simp
  | add _ _ _ _ hu hv => rw [add_lie]; exact add_mem hu hv
  | mem a x hx =>
    by_cases ha : 0 ≤ (a H₀).re
    · have hxr : x ∈ rootSpace H (a : H → ℂ) := by simpa [ha] using hx
      induction hy using LieSubmodule.iSup_induction' with
      | zero => simp
      | add _ _ _ _ hu hv => rw [lie_add]; exact add_mem hu hv
      | mem b y hy =>
        by_cases hb : 0 < (b H₀).re
        · have hyr : y ∈ rootSpace H (b : H → ℂ) := by simpa [hb] using hy
          apply LieSubmodule.mem_iSup_of_mem (a + b)
          apply LieSubmodule.mem_iSup_of_mem (by
            simpa only [LinearMap.add_apply, Complex.add_re] using
              add_pos_of_nonneg_of_pos ha hb)
          exact LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hxr hyr
        · have hy0 : y = 0 := by simpa [hb] using hy
          simp [hy0]
    · have hx0 : x = 0 := by simpa [ha] using hx
      simp [hx0]

variable [FiniteDimensional ℂ L]

/-- The zero and strictly positive real-grade summands intersect trivially. -/
theorem disjoint_zero_positive_rootSubalgebra (H₀ : H) :
    Disjoint (zeroRealRootSubalgebra H H₀).toSubmodule
      (positiveRootSubalgebra H H₀).toSubmodule := by
  have hind : iSupIndep fun a : Module.Dual ℂ H ↦
      (rootSpace H (a : H → ℂ)).toSubmodule :=
    LieSubmodule.iSupIndep_toSubmodule.mpr
      ((iSupIndep_genWeightSpace ℂ H L).comp DFunLike.coe_injective)
  have hdisj : Disjoint {a : Module.Dual ℂ H | (a H₀).re = 0}
      {a : Module.Dual ℂ H | 0 < (a H₀).re} := by
    apply Set.disjoint_left.mpr
    intro a ha hb
    change (a H₀).re = 0 at ha
    change 0 < (a H₀).re at hb
    exact (not_lt_of_ge (le_of_eq ha)) hb
  rw [zeroRealRootSubalgebra_toSubmodule]
  simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  exact hind.disjoint_biSup_biSup hdisj

end ClassicalFPP
