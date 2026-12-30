import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootTriangularDecomposition

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups

set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  (h : LieSubalgebra ℂ L) [LieRing.IsNilpotent h]
  (q : LieSubalgebra ℂ L) (H : h) (hH : (H : L) ∈ q)
  (ψ : q →ₗ⁅ℂ⁆ ℂ)

include hH in
private theorem character_genWeight_eq_zero
    (α : Module.Dual ℂ h) (hα : α H ≠ 0) (x : q)
    (hx : (x : L) ∈ rootSpace h (α : h → ℂ)) : ψ x = 0 := by
  let HQ : q := ⟨H, hH⟩
  let B : Module.End ℂ q := LieAlgebra.ad ℂ q HQ - (α H) • 1
  let A : Module.End ℂ L := LieModule.toEnd ℂ h L H - (α H) • 1
  have hp (k : ℕ) (z : q) : ((B ^ k) z : L) = (A ^ k) (z : L) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ' B, pow_succ' A, Module.End.mul_apply, Module.End.mul_apply]
      change ⁅(H : L), ((B ^ k) z : L)⁆ - (α H) • ((B ^ k) z : L) = _
      rw [ih]
      rfl
  have hc (k : ℕ) (z : q) : ψ ((B ^ k) z) = (-(α H)) ^ k * ψ z := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' B, Module.End.mul_apply]
      change ψ (⁅HQ, (B ^ k) z⁆ - (α H) • ((B ^ k) z)) = _
      rw [map_sub, map_smul, ψ.map_lie]
      have hz : ⁅ψ HQ, ψ ((B ^ k) z)⁆ = 0 := by
        change ψ HQ * ψ ((B ^ k) z) - ψ ((B ^ k) z) * ψ HQ = 0
        exact sub_eq_zero.mpr (mul_comm _ _)
      rw [hz, zero_sub, ih, pow_succ']
      simp only [smul_eq_mul]
      ring
  obtain ⟨k, hk⟩ := (LieModule.mem_genWeightSpace L (α : h → ℂ) (x : L)).mp hx H
  have hz : (B ^ k) x = 0 := Subtype.ext ((hp k x).trans hk)
  have he := hc k x
  rw [hz, map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero k (neg_ne_zero.mpr hα))

include hH in
/-- A Lie algebra character vanishes on the positive root subalgebra
whenever its domain contains that subalgebra and its defining Cartan element. -/
theorem lieCharacter_positiveRootSubalgebra_eq_zero
    (hpos : positiveRootSubalgebra h H ≤ q) (x : positiveRootSubalgebra h H) :
    ψ ⟨x.val, hpos x.property⟩ = 0 := by
  let K : Submodule ℂ L := ψ.toLinearMap.ker.map q.toSubmodule.subtype
  have hle : (positiveRootSubalgebra h H).toSubmodule ≤ K := by
    simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun α ↦ iSup_le fun hα ↦ ?_
    intro X hX
    have hxpos : X ∈ positiveRootSubalgebra h H :=
      LieSubmodule.mem_iSup_of_mem α (LieSubmodule.mem_iSup_of_mem hα hX)
    let XQ : q := ⟨X, hpos hxpos⟩
    refine ⟨XQ, ?_, rfl⟩
    have hne : α H ≠ 0 := by
      intro hz
      simp [hz] at hα
    exact character_genWeight_eq_zero h q H hH ψ α hne XQ hX
  obtain ⟨y, hy, he⟩ := hle x.property
  have he' : y = ⟨x.val, hpos x.property⟩ := Subtype.ext he
  change ψ y = 0 at hy
  exact he' ▸ hy

/-- A character of a subalgebra containing the Cartan vanishes on its
intersection with the positive root subalgebra. The entire positive root
subalgebra need not belong to the character's domain. -/
theorem lieCharacter_positiveIntersection_eq_zero [FiniteDimensional ℂ L]
    (hq : h ≤ q) (x : q) (hx : (x : L) ∈ positiveRootSubalgebra h H) : ψ x = 0 := by
  let U : LieSubmodule ℂ h L :=
    { q.toSubmodule with lie_mem := fun {T _} hy ↦ q.lie_mem (hq T.property) hy }
  let N : LieSubmodule ℂ h L := U ⊓
    ⨆ α : Module.Dual ℂ h, ⨆ (_ : 0 < (α H).re), rootSpace h (α : h → ℂ)
  let K : Submodule ℂ L := ψ.toLinearMap.ker.map q.toSubmodule.subtype
  have hN : N.toSubmodule ≤ K := by
    rw [LieModule.eq_iSup_inf_genWeightSpace ℂ h L N, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun α ↦ ?_
    intro y hy
    by_cases hα : 0 < ((α : Module.Dual ℂ h) H).re
    · refine ⟨⟨y, hy.1.1⟩, ?_, rfl⟩
      have hne : (α : Module.Dual ℂ h) H ≠ 0 := by
        intro he
        simp [he] at hα
      exact character_genWeight_eq_zero h q H (hq H.property) ψ (α : Module.Dual ℂ h) hne
        ⟨y, hy.1.1⟩ hy.2
    · have hyn : y ∈ nonnegativeRootSubalgebra h (-H) := by
        apply LieSubmodule.mem_iSup_of_mem (α : Module.Dual ℂ h)
        apply LieSubmodule.mem_iSup_of_mem
          (show 0 ≤ ((α : Module.Dual ℂ h) (-H)).re by
            simpa only [map_neg, Complex.neg_re, neg_nonneg] using le_of_not_gt hα)
        exact hy.2
      have hy0 : y = 0 := by
        apply (Submodule.mem_bot ℂ).mp
        rw [← (isCompl_positive_nonpositive_rootSubalgebra h H).disjoint.eq_bot]
        exact ⟨hy.1.2, hyn⟩
      exact hy0 ▸ K.zero_mem
  obtain ⟨y, hy, he⟩ := hN (show (x : L) ∈ N from ⟨x.property, hx⟩)
  exact (congrArg ψ (Subtype.ext he)).symm.trans hy

end ClassicalFPP.SectionFour

