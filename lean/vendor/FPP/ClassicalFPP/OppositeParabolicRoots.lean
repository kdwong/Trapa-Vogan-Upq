import ClassicalFPP.WeaklyGoodRealization
import Mathlib.LinearAlgebra.Projection
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootTriangularDecomposition

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- The nilradical for the opposite grading. -/
abbrev oppositeRadical : LieSubalgebra ℂ 𝔤 := positiveRootSubalgebra Q.C.h (-Q.grading)

theorem parabolic_eq_nonnegative_submodule :
    Q.q.toSubmodule = (nonnegativeRootSubalgebra Q.C.h Q.grading).toSubmodule := by
  rw [Q.parabolic_space]
  simp only [nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  have hzero : (rootSpace Q.C.h (0 : Q.C.h → ℂ)).toSubmodule = Q.C.h.toSubmodule := by
    rw [rootSpace_zero_eq]
    rfl
  apply le_antisymm
  · refine sup_le ?_ (iSup_le fun α ↦ iSup_le fun hα ↦ ?_)
    · rw [← hzero]
      exact le_iSup_of_le (0 : Module.Dual ℂ Q.C.h) (le_iSup_of_le (by simp) le_rfl)
    · exact le_iSup_of_le α.1.toLinear (le_iSup_of_le hα le_rfl)
  · refine iSup_le fun β ↦ iSup_le fun hb ↦ ?_
    by_cases hβ : β = 0
    · subst β
      exact hzero.le.trans le_sup_left
    · by_cases hR : rootSpace Q.C.h (β : Q.C.h → ℂ) = ⊥
      · simp only [hR, LieSubmodule.bot_toSubmodule, bot_le]
      · let w : Weight ℂ Q.C.h 𝔤 := ⟨β, hR⟩
        have hw : w.IsNonZero := fun h ↦ hβ (DFunLike.coe_injective h)
        let α : Q.C.h.root := ⟨w, by simpa [LieSubalgebra.root] using hw⟩
        exact le_sup_of_le_right (le_iSup_of_le α (le_iSup_of_le hb le_rfl))

/-- The parabolic and opposite nilradical are complementary. -/
theorem isCompl_parabolic_oppositeRadical :
    IsCompl Q.q.toSubmodule Q.oppositeRadical.toSubmodule := by
  rw [Q.parabolic_eq_nonnegative_submodule]
  simpa only [oppositeRadical, neg_neg] using
    (isCompl_positive_nonpositive_rootSubalgebra Q.C.h (-Q.grading)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem zeroGrade_lie_opposite {α : Module.Dual ℂ Q.C.h}
    (hα : (α Q.grading).re = 0) {x y : 𝔤}
    (hx : x ∈ rootSpace Q.C.h (α : Q.C.h → ℂ)) (hy : y ∈ Q.oppositeRadical) :
    ⁅x, y⁆ ∈ Q.oppositeRadical := by
  change y ∈ ⨆ β : Module.Dual ℂ Q.C.h, ⨆ (_ : 0 < (β (-Q.grading)).re),
    rootSpace Q.C.h (β : Q.C.h → ℂ) at hy
  induction hy using LieSubmodule.iSup_induction' with
  | zero =>
    have he : ⁅x, (0 : 𝔤)⁆ = 0 := lie_zero x
    exact he.symm ▸ Q.oppositeRadical.zero_mem
  | add y z _ _ hy hz => exact (lie_add x y z).symm ▸ Q.oppositeRadical.add_mem hy hz
  | mem β y hy =>
    by_cases hb : 0 < (β (-Q.grading)).re
    · have hyr : y ∈ rootSpace Q.C.h (β : Q.C.h → ℂ) := by simpa only [iSup_pos hb] using hy
      change ⁅x, y⁆ ∈ ⨆ γ : Module.Dual ℂ Q.C.h, ⨆ (_ : 0 < (γ (-Q.grading)).re),
        rootSpace Q.C.h (γ : Q.C.h → ℂ)
      have hsum : 0 < ((α + β) (-Q.grading)).re := by
        simpa [LinearMap.add_apply, map_neg, Complex.add_re, Complex.neg_re, hα] using hb
      exact LieSubmodule.mem_iSup_of_mem (α + β) (LieSubmodule.mem_iSup_of_mem hsum
        (LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hx hyr))
    · have hy0 : y = 0 := by simpa only [iSup_neg hb, LieSubmodule.mem_bot] using hy
      subst y
      have he : ⁅x, (0 : 𝔤)⁆ = 0 := lie_zero x
      exact he.symm ▸ Q.oppositeRadical.zero_mem

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- The Levi normalizes the opposite nilradical. -/
theorem lie_mem_oppositeRadical (X : Q.l) (Y : Q.oppositeRadical) :
    ⁅(X : 𝔤), (Y : 𝔤)⁆ ∈ Q.oppositeRadical := by
  let f : 𝔤 →ₗ[ℂ] 𝔤 := (LieAlgebra.ad ℂ 𝔤).toLinearMap.flip (Y : 𝔤)
  have hle : Q.l.toSubmodule ≤ Q.oppositeRadical.toSubmodule.comap f := by
    rw [Q.levi_space]
    refine sup_le ?_ (iSup_le fun α ↦ iSup_le fun hα ↦ ?_)
    · intro x hx
      change ⁅x, (Y : 𝔤)⁆ ∈ Q.oppositeRadical
      exact (show LieSubmodule ℂ Q.C.h 𝔤 from ⨆ β : Module.Dual ℂ Q.C.h,
        ⨆ (_ : 0 < (β (-Q.grading)).re), rootSpace Q.C.h (β : Q.C.h → ℂ)).lie_mem
        (x := ⟨x, hx⟩) Y.property
    · intro x hx
      change ⁅x, (Y : 𝔤)⁆ ∈ Q.oppositeRadical
      exact Q.zeroGrade_lie_opposite (α := α.1.toLinear) hα hx Y.property
  exact hle X.property


private def radicalBracket (X Y : Q.l) (A B : Q.oppositeRadical) : Q.oppositeRadical :=
  ⟨⁅(X : 𝔤), (B : 𝔤)⁆ + ⁅(A : 𝔤), (Y : 𝔤)⁆ + ⁅(A : 𝔤), (B : 𝔤)⁆,
    Q.oppositeRadical.add_mem
      (Q.oppositeRadical.add_mem (Q.lie_mem_oppositeRadical X B)
        (by rw [← lie_skew]; exact Q.oppositeRadical.neg_mem (Q.lie_mem_oppositeRadical Y A)))
      (Q.oppositeRadical.lie_mem A.property B.property)⟩

private theorem bracket_decomposition (X Y : Q.l) (A B : Q.oppositeRadical) :
    ⁅(X : 𝔤) + (A : 𝔤), (Y : 𝔤) + (B : 𝔤)⁆ =
      ((⁅X, Y⁆ : Q.l) : 𝔤) + (Q.radicalBracket X Y A B : 𝔤) := by
  change _ = ⁅(X : 𝔤), (Y : 𝔤)⁆ +
    (⁅(X : 𝔤), (B : 𝔤)⁆ + ⁅(A : 𝔤), (Y : 𝔤)⁆ + ⁅(A : 𝔤), (B : 𝔤)⁆)
  simp only [add_lie, lie_add]
  abel

/-- The opposite parabolic is the sum of the common Levi and the
opposite nilradical. -/
def oppositeParabolic : LieSubalgebra ℂ 𝔤 where
  toSubmodule := Q.l.toSubmodule ⊔ Q.oppositeRadical.toSubmodule
  lie_mem' := by
    intro x y hx hy
    obtain ⟨X, hlX, A, hmA, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨Y, hlY, B, hmB, rfl⟩ := Submodule.mem_sup.mp hy
    have e := Q.bracket_decomposition ⟨X, hlX⟩ ⟨Y, hlY⟩ ⟨A, hmA⟩ ⟨B, hmB⟩
    exact Submodule.mem_sup.mpr
      ⟨_, (⁅(⟨X, hlX⟩ : Q.l), (⟨Y, hlY⟩ : Q.l)⁆ : Q.l).property, _,
        (Q.radicalBracket ⟨X, hlX⟩ ⟨Y, hlY⟩ ⟨A, hmA⟩ ⟨B, hmB⟩).property, e.symm⟩

theorem exists_opposite_split (x : Q.oppositeParabolic) :
    ∃ (X : Q.l) (A : Q.oppositeRadical), (x : 𝔤) = (X : 𝔤) + (A : 𝔤) := by
  obtain ⟨X, hl, A, hm, e⟩ := Submodule.mem_sup.mp x.property
  exact ⟨⟨X, hl⟩, ⟨A, hm⟩, e.symm⟩

private def oppositeLeviLinear : Q.oppositeParabolic →ₗ[ℂ] Q.l :=
  Q.projection.toLinearMap.comp
    ((Q.q.toSubmodule.projectionOnto Q.oppositeRadical.toSubmodule
      Q.isCompl_parabolic_oppositeRadical).comp Q.oppositeParabolic.incl.toLinearMap)

private theorem oppositeLeviLinear_apply (x : Q.oppositeParabolic) (X : Q.l)
    (A : Q.oppositeRadical) (e : (x : 𝔤) = (X : 𝔤) + (A : 𝔤)) :
    Q.oppositeLeviLinear x = X := by
  let q := Q.q.toSubmodule.projectionOnto Q.oppositeRadical.toSubmodule
    Q.isCompl_parabolic_oppositeRadical
  let Xq := LieSubalgebra.inclusion Q.levi_le_parabolic X
  change Q.projection (q (x : 𝔤)) = X
  have e' : (x : 𝔤) = (Xq : 𝔤) + (A : 𝔤) := e
  rw [e', map_add]
  have hX : q (Xq : 𝔤) = Xq := Submodule.projectionOnto_apply_left _ _
  have hA : q (A : 𝔤) = 0 := Submodule.projectionOnto_apply_right _ _
  rw [hX, hA, add_zero, Q.projection_levis]

/-- The retraction from the opposite parabolic to its common Levi. -/
def oppositeLeviProjection : Q.oppositeParabolic →ₗ⁅ℂ⁆ Q.l where
  toLinearMap := Q.oppositeLeviLinear
  map_lie' := by
    intro x y
    obtain ⟨X, A, eX⟩ := Q.exists_opposite_split x
    obtain ⟨Y, B, eY⟩ := Q.exists_opposite_split y
    have e : ((⁅x, y⁆ : Q.oppositeParabolic) : 𝔤) =
        ((⁅X, Y⁆ : Q.l) : 𝔤) + (Q.radicalBracket X Y A B : 𝔤) := by
      change ⁅(x : 𝔤), (y : 𝔤)⁆ = _
      rw [eX, eY, Q.bracket_decomposition]
    exact (Q.oppositeLeviLinear_apply ⁅x, y⁆ ⁅X, Y⁆ _ e).trans
      (congrArg₂ (fun a b : Q.l ↦ ⁅a, b⁆) (Q.oppositeLeviLinear_apply x X A eX)
        (Q.oppositeLeviLinear_apply y Y B eY)).symm

theorem oppositeLeviProjection_apply (x : Q.oppositeParabolic) (X : Q.l)
    (A : Q.oppositeRadical) (e : (x : 𝔤) = (X : 𝔤) + (A : 𝔤)) :
    Q.oppositeLeviProjection x = X := Q.oppositeLeviLinear_apply x X A e

end ClassicalFPP.ProperThetaStableParabolic
