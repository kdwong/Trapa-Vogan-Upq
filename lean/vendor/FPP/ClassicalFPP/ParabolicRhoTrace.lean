import ClassicalFPP.ParabolicRhoShift
import ClassicalFPP.ParabolicNormalization
import Mathlib.Algebra.DirectSum.LinearMap

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a u

variable {A₀ B : Type a} {g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "Φ" => Q.C.h.root
private abbrev radicalRootSpace (α : Φ) : Submodule ℂ 𝔤 :=
  (rootSpace Q.C.h (α.val : Q.C.h → ℂ)).toSubmodule

local notation "Nα" => radicalRootSpace Q

private noncomputable def radicalRoots : Finset Φ := by
  classical
  exact Finset.univ.filter (fun α : Φ ↦ 0 < (α.1 Q.grading).re)

private theorem radicalRoots_mem (α : Φ) :
    α ∈ radicalRoots Q ↔ 0 < (α.1 Q.grading).re := by
  classical
  simp [radicalRoots]

private theorem radical_iSup :
    Q.u.toSubmodule = ⨆ α ∈ radicalRoots Q, Nα α := by
  classical
  simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  apply le_antisymm
  · refine iSup₂_le fun a ha ↦ ?_
    by_cases hw : rootSpace Q.C.h (a : Q.C.h → ℂ) = ⊥
    · rw [hw, LieSubmodule.bot_toSubmodule]
      exact bot_le
    let w : Weight ℂ Q.C.h 𝔤 := ⟨a, hw⟩
    have hn : w.IsNonZero := by
      intro hz
      have he : a Q.grading = 0 := congrFun hz Q.grading
      simpa [he] using ha
    let α : Φ := ⟨w, by simpa [LieSubalgebra.root] using hn⟩
    have ha' : α ∈ radicalRoots Q := (radicalRoots_mem Q α).mpr ha
    exact le_iSup_of_le α (le_iSup (fun _ : α ∈ radicalRoots Q ↦ Nα α) ha')
  · refine iSup₂_le fun α hα ↦ ?_
    let f := fun a : Module.Dual ℂ Q.C.h ↦
      ⨆ (_ : 0 < (a Q.grading).re), (rootSpace Q.C.h (a : Q.C.h → ℂ)).toSubmodule
    exact (le_iSup (fun _ : 0 < (α.1 Q.grading).re ↦ Nα α) ((radicalRoots_mem Q α).mp hα)).trans
      (le_iSup f (Q.C.rootSystem.root α))

set_option maxHeartbeats 500000 in
private theorem radical_trace_cartan (X : Q.C.h) :
    LinearMap.trace ℂ Q.u (Q.radicalAction
      (LieSubalgebra.inclusion (Q.cartan_le_levi.trans Q.levi_le_parabolic) X)) =
      ∑ α ∈ radicalRoots Q, Q.C.rootSystem.root α X := by
  classical
  let f : Module.End ℂ 𝔤 := LieAlgebra.ad ℂ 𝔤 (X : 𝔤)
  let Y : Q.q := LieSubalgebra.inclusion (Q.cartan_le_levi.trans Q.levi_le_parabolic) X
  have eigen (α : Φ) (v : 𝔤) (hv : v ∈ Nα α) :
      f v = Q.C.rootSystem.root α X • v :=
    IsKilling.lie_eq_smul_of_mem_rootSpace hv X
  have hf (α : Φ) : Set.MapsTo f (Nα α) (Nα α) := fun v hv ↦ by
    rw [eigen α v hv]
    exact (Nα α).smul_mem _ hv
  have hU : Set.MapsTo f Q.u.toSubmodule Q.u.toSubmodule := fun v hv ↦ by
    have he := Q.radical_lie Y ⟨v, hv⟩
    change (Q.radicalAction Y ⟨v, hv⟩ : 𝔤) = f v at he
    rw [← he]
    exact (Q.radicalAction Y ⟨v, hv⟩).property
  have he : f.restrict hU = Q.radicalAction Y := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact (Q.radical_lie Y v).symm
  have hind : iSupIndep (fun α : radicalRoots Q ↦ Nα α.val) := by
    have h := LieSubmodule.iSupIndep_toSubmodule.mpr
      (iSupIndep_genWeightSpace' ℂ Q.C.h 𝔤)
    exact h.comp (Subtype.val_injective.comp Subtype.val_injective)
  have hdiag (α : Φ) :
      f.restrict (hf α) = (Q.C.rootSystem.root α X) • LinearMap.id := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact eigen α v v.property
  have htrace (α : Φ) :
      LinearMap.trace ℂ (Nα α) (f.restrict (hf α)) = Q.C.rootSystem.root α X := by
    have hdim : Module.finrank ℂ (Nα α) = 1 := IsKilling.finrank_rootSpace_eq_one α.val (LieSubalgebra.isNonZero_coe_root α)
    rw [hdiag, map_smul, LinearMap.trace_id, hdim]
    simp
  have hsum := LinearMap.trace_eq_sum_trace_restrict_of_eq_biSup (N := Nα) (radicalRoots Q) hind hf
    Q.u.toSubmodule (radical_iSup Q) hU
  exact (congrArg (LinearMap.trace ℂ Q.u) he.symm).trans
    (hsum.trans (Finset.sum_congr rfl (fun α _ ↦ htrace α)))

/-- Half the trace of the nilradical action is the Levi character giving the
nilradical half-sum on the Cartan. -/
def leviRhoUCharacter : Q.l →ₗ⁅ℂ⁆ ℂ :=
  { (parabolicHalfTrace Q.radicalAction).comp (LieSubalgebra.inclusion Q.levi_le_parabolic).toLinearMap with
    map_lie' := by
      intro x y
      let j := LieSubalgebra.inclusion Q.levi_le_parabolic
      change parabolicHalfTrace Q.radicalAction (j ⁅x, y⁆) = _
      rw [LieHom.map_lie, parabolicHalfTrace_lie]
      exact (sub_eq_zero.mpr (mul_comm _ _)).symm }

/-- The nilradical half-sum agrees with the trace character used by normalized
algebraic induction. -/
theorem leviRhoUCharacter_restrict (X : Q.C.h) :
    Q.leviRhoUCharacter (LieSubalgebra.inclusion Q.cartan_le_levi X) = Q.rhoU X := by
  classical
  change (1 / 2 : ℂ) * LinearMap.trace ℂ Q.u (Q.radicalAction
    (LieSubalgebra.inclusion (Q.cartan_le_levi.trans Q.levi_le_parabolic) X)) = Q.rhoU X
  rw [radical_trace_cartan Q X]
  unfold rhoU
  rw [LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply]
  rfl

end ClassicalFPP.ProperThetaStableParabolic
