import ClassicalFPP.RootGradedLeviDecomposition
import Mathlib.LinearAlgebra.Projection

/-! Projection onto the zero real-grade root spaces. -/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra LieModule Langlands.RealCoveringGroups

namespace ClassicalFPP

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  (H : LieSubalgebra ℂ L) [LieRing.IsNilpotent H] (H₀ : H)

/-- The sum of the root spaces of nonzero real grade. -/
def nonzeroRealRootSubmodule : Submodule ℂ L :=
  ⨆ a : Module.Dual ℂ H,
    ⨆ (_ : (a H₀).re ≠ 0), (rootSpace H (a : H → ℂ)).toSubmodule

theorem zeroRealRootSubalgebra_isCompl_nonzero :
    IsCompl (zeroRealRootSubalgebra H H₀).toSubmodule
      (nonzeroRealRootSubmodule H H₀) := by
  have hi : iSupIndep (fun a : Module.Dual ℂ H ↦
      (rootSpace H (a : H → ℂ)).toSubmodule) :=
    LieSubmodule.iSupIndep_toSubmodule.mpr
      ((iSupIndep_genWeightSpace ℂ H L).comp DFunLike.coe_injective)
  constructor
  · rw [zeroRealRootSubalgebra_toSubmodule, nonzeroRealRootSubmodule]
    exact hi.disjoint_biSup_biSup
      (Set.disjoint_left.mpr fun a hz hn ↦ hn hz)
  · rw [codisjoint_iff]
    apply top_unique
    have ht := congrArg LieSubmodule.toSubmodule
      (LieModule.iSup_genWeightSpace_eq_top' ℂ H L)
    simp only [LieSubmodule.top_toSubmodule] at ht
    rw [← ht, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun a ↦ ?_
    by_cases hz : (a H₀).re = 0
    · apply le_sup_of_le_left
      rw [zeroRealRootSubalgebra_toSubmodule]
      exact le_iSup_of_le a (le_iSup_of_le hz le_rfl)
    · apply le_sup_of_le_right
      exact le_iSup_of_le a (le_iSup_of_le hz le_rfl)

theorem positiveRootSubalgebra_le_nonzero :
    (positiveRootSubalgebra H H₀).toSubmodule ≤
      nonzeroRealRootSubmodule H H₀ := by
  change (⨆ a : Module.Dual ℂ H,
    ⨆ (_ : 0 < (a H₀).re), rootSpace H (a : H → ℂ)).toSubmodule ≤ _
  simp only [LieSubmodule.iSup_toSubmodule]
  exact iSup_le fun a ↦ iSup_le fun ha ↦
    le_iSup_of_le a (le_iSup_of_le (ne_of_gt ha) le_rfl)

/-- Linear projection onto the zero-grade algebra along all nonzero grades. -/
def zeroRealRootProjection : L →ₗ[ℂ] zeroRealRootSubalgebra H H₀ :=
  (zeroRealRootSubalgebra H H₀).toSubmodule.projectionOnto
    (nonzeroRealRootSubmodule H H₀)
    (zeroRealRootSubalgebra_isCompl_nonzero H H₀)

theorem zeroRealRootProjection_left (x : zeroRealRootSubalgebra H H₀) :
    zeroRealRootProjection H H₀ (x : L) = x :=
  Submodule.projectionOnto_apply_left _ _

theorem zeroRealRootProjection_positive
    (y : positiveRootSubalgebra H H₀) :
    zeroRealRootProjection H H₀ (y : L) = 0 :=
  Submodule.projectionOnto_apply_of_mem_right _
    (positiveRootSubalgebra_le_nonzero H H₀ y.property)

theorem zeroRealRootSubalgebra_le_nonnegative :
    zeroRealRootSubalgebra H H₀ ≤ nonnegativeRootSubalgebra H H₀ := by
  change (zeroRealRootSubalgebra H H₀).toSubmodule ≤
    (nonnegativeRootSubalgebra H H₀).toSubmodule
  rw [nonnegative_eq_zero_sup_positive]
  exact le_sup_left

theorem nonnegativeRootSubalgebra_exists_split
    (x : nonnegativeRootSubalgebra H H₀) :
    ∃ (z : zeroRealRootSubalgebra H H₀)
      (u : positiveRootSubalgebra H H₀),
      (x : L) = (z : L) + (u : L) := by
  have hx : (x : L) ∈ (zeroRealRootSubalgebra H H₀).toSubmodule ⊔
      (positiveRootSubalgebra H H₀).toSubmodule := by
    rw [← nonnegative_eq_zero_sup_positive]
    exact x.property
  obtain ⟨z, hz, u, hu, he⟩ := Submodule.mem_sup.mp hx
  exact ⟨⟨z, hz⟩, ⟨u, hu⟩, he.symm⟩

theorem zeroRealRootProjection_split (x : L)
    (z : zeroRealRootSubalgebra H H₀)
    (u : positiveRootSubalgebra H H₀)
    (he : x = (z : L) + (u : L)) :
    zeroRealRootProjection H H₀ x = z := by
  rw [he, map_add, zeroRealRootProjection_left, zeroRealRootProjection_positive,
    add_zero]

private def positiveBracket
    (z w : zeroRealRootSubalgebra H H₀)
    (u v : positiveRootSubalgebra H H₀) :
    positiveRootSubalgebra H H₀ := by
  refine ⟨⁅(z : L), (v : L)⁆ + ⁅(u : L), (w : L)⁆ + ⁅(u : L), (v : L)⁆, ?_⟩
  apply (positiveRootSubalgebra H H₀).add_mem
  · apply (positiveRootSubalgebra H H₀).add_mem
    · exact nonnegative_lie_positive H H₀
        (zeroRealRootSubalgebra_le_nonnegative H H₀ z.property) v.property
    · rw [← lie_skew]
      exact (positiveRootSubalgebra H H₀).neg_mem
        (nonnegative_lie_positive H H₀
          (zeroRealRootSubalgebra_le_nonnegative H H₀ w.property) u.property)
  · exact (positiveRootSubalgebra H H₀).lie_mem u.property v.property

private theorem bracket_split
    (z w : zeroRealRootSubalgebra H H₀)
    (u v : positiveRootSubalgebra H H₀) :
    ⁅(z : L) + (u : L), (w : L) + (v : L)⁆ =
      ((⁅z, w⁆ : zeroRealRootSubalgebra H H₀) : L) +
        (positiveBracket H H₀ z w u v : L) := by
  change _ = ⁅(z : L), (w : L)⁆ +
    (⁅(z : L), (v : L)⁆ + ⁅(u : L), (w : L)⁆ + ⁅(u : L), (v : L)⁆)
  simp only [add_lie, lie_add]
  abel

/-- The zero-grade projection is a Lie homomorphism on the nonnegative
parabolic, with kernel the positive-grade radical. -/
def nonnegativeRootLeviProjection :
    nonnegativeRootSubalgebra H H₀ →ₗ⁅ℂ⁆ zeroRealRootSubalgebra H H₀ where
  toLinearMap :=
    (zeroRealRootProjection H H₀).comp
      (nonnegativeRootSubalgebra H H₀).incl.toLinearMap
  map_lie' := by
    intro x y
    obtain ⟨z, u, hx⟩ := nonnegativeRootSubalgebra_exists_split H H₀ x
    obtain ⟨w, v, hy⟩ := nonnegativeRootSubalgebra_exists_split H H₀ y
    have he : ((⁅x, y⁆ : nonnegativeRootSubalgebra H H₀) : L) =
        ((⁅z, w⁆ : zeroRealRootSubalgebra H H₀) : L) +
          (positiveBracket H H₀ z w u v : L) := by
      change ⁅(x : L), (y : L)⁆ = _
      rw [hx, hy, bracket_split]
    change zeroRealRootProjection H H₀
      ((⁅x, y⁆ : nonnegativeRootSubalgebra H H₀) : L) =
      ⁅zeroRealRootProjection H H₀ (x : L),
        zeroRealRootProjection H H₀ (y : L)⁆
    exact (zeroRealRootProjection_split H H₀ _ ⁅z, w⁆ _ he).trans
      (congrArg₂ (fun a b : zeroRealRootSubalgebra H H₀ ↦ ⁅a, b⁆)
        (zeroRealRootProjection_split H H₀ _ z u hx)
        (zeroRealRootProjection_split H H₀ _ w v hy)).symm

end ClassicalFPP
