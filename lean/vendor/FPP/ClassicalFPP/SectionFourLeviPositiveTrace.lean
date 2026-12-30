import ClassicalFPP.ParabolicLeviPositiveProjection
import ClassicalFPP.ParabolicRhoTrace

/-! The positive Levi half-sum as an actual adjoint trace. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators Classical

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
universe a g
variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "G" => ℂ ⊗[ℝ] g₀
local notation "h" => Q.C.h
local notation "N" => Q.leviPositiveRootSubalgebra
local notation "Φ" => Q.C.h.root
local notation "Rα" => fun α : Φ ↦ (rootSpace h (α.1 : h → ℂ)).toSubmodule
local notation "S" => Finset.univ.filter (fun α : Φ ↦
  Q.C.rootBase.IsPos α ∧ (α.1 Q.grading).re = 0)

private def positiveLeviSpace : LieSubmodule ℂ h G where
  toSubmodule := Q.l.toSubmodule ⊓ (positiveRootSubalgebra h Q.C.positiveElement).toSubmodule
  lie_mem := by
    intro H x hx
    refine ⟨Q.l.lie_mem (Q.cartan_le_levi H.property) hx.1, ?_⟩
    exact (⨆ α : Module.Dual ℂ h, ⨆ (_ : 0 < (α Q.C.positiveElement).re),
      rootSpace h (α : h → ℂ)).lie_mem hx.2

private theorem positive_weight {χ : Weight ℂ h G} {x : G} (hx : x ≠ 0)
    (hχ : x ∈ rootSpace h χ) (hp : x ∈ positiveRootSubalgebra h Q.C.positiveElement) :
    0 < (χ Q.C.positiveElement).re := by
  by_contra hn
  let f := fun α : Module.Dual ℂ h ↦ rootSpace h (α : h → ℂ)
  let T : Set (Module.Dual ℂ h) := {α | 0 < (α Q.C.positiveElement).re}
  have hi : iSupIndep f := (iSupIndep_genWeightSpace (M := G) (L := h) (R := ℂ)).comp
    (fun α β he ↦ DFunLike.coe_injective he)
  have hd := LieSubmodule.disjoint_toSubmodule.mpr
    (hi.disjoint_biSup (x := χ.toLinear) (y := T) (show χ.toLinear ∉ T from hn))
  exact hx (Submodule.disjoint_def.mp hd x hχ hp)

private theorem positiveLeviSpace_iSup :
    (positiveLeviSpace Q).toSubmodule = ⨆ α ∈ S, Rα α := by
  apply le_antisymm
  · rw [congrArg LieSubmodule.toSubmodule (eq_iSup_inf_genWeightSpace («N» := positiveLeviSpace Q)),
      LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun χ x hx ↦ ?_
    by_cases hx0 : x = 0
    · rw [hx0]; exact Submodule.zero_mem _
    have hp := positive_weight Q hx0 hx.2 hx.1.2
    have hn : χ.IsNonZero := by
      intro hz
      have he : χ Q.C.positiveElement = 0 := congrFun hz Q.C.positiveElement
      rw [he, Complex.zero_re] at hp
      exact (lt_irrefl _ hp)
    let α : Φ := ⟨χ, by simpa [LieSubalgebra.root] using hn⟩
    have hg : α.1 Q.grading = 0 :=
      (smul_eq_zero.mp ((IsKilling.lie_eq_smul_of_mem_rootSpace hx.2 Q.grading).symm.trans
        (Q.grading_centralizes_levi ⟨x, hx.1.1⟩))).resolve_right hx0
    have hs : α ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Q.C.rootBase_isPos_iff α).mpr hp, by rw [hg]; rfl⟩
    have hle : Rα α ≤ ⨆ β ∈ S, Rα β :=
      le_iSup_of_le α (le_iSup_of_le hs le_rfl)
    exact hle hx.2
  · refine iSup₂_le fun α hα x hx ↦ ?_
    have hs := (Finset.mem_filter.mp hα).2
    refine ⟨?_, ?_⟩
    · have hle : Rα α ≤ Q.l.toSubmodule := by
        rw [Q.levi_space]
        exact le_sup_of_le_right (le_iSup_of_le α (le_iSup_of_le hs.2 le_rfl))
      exact hle hx
    · exact LieSubmodule.mem_iSup_of_mem (α.1 : Module.Dual ℂ h)
        (LieSubmodule.mem_iSup_of_mem ((Q.C.rootBase_isPos_iff α).mp hs.1) hx)

/-- Every actual Cartan adjoint action on the positive Levi algebra has
trace twice the positive Levi half-sum. -/
theorem leviPositive_half_trace (H : h) (A : Module.End ℂ N)
    (hA : ∀ x : N, ((A x : Q.l) : G) = ⁅(H : G), ((x : Q.l) : G)⁆) :
    Q.rhoL H = (1 / 2 : ℂ) * LinearMap.trace ℂ N A := by
  let E : N ≃ₗ[ℂ] positiveLeviSpace Q :=
    { toFun := fun x ↦ ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let f : Module.End ℂ G := LieAlgebra.ad ℂ G H.val
  have hf (α : Φ) : Set.MapsTo f (Rα α) (Rα α) := fun x hx ↦ by
    rw [show f x = Q.C.rootSystem.root α H • x from IsKilling.lie_eq_smul_of_mem_rootSpace hx H]
    exact (Rα α).smul_mem _ hx
  have hT : Set.MapsTo f (positiveLeviSpace Q).toSubmodule (positiveLeviSpace Q).toSubmodule :=
    fun x hx ↦ (positiveLeviSpace Q).lie_mem hx
  have he : E.conj A = f.restrict hT := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact hA (E.symm x)
  have hind : iSupIndep (fun α : S ↦ Rα α.val) :=
    (LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace' ℂ h G)).comp
      (Subtype.val_injective.comp Subtype.val_injective)
  have ht (α : Φ) : LinearMap.trace ℂ (Rα α) (f.restrict (hf α)) = Q.C.rootSystem.root α H := by
    have hd : f.restrict (hf α) = (Q.C.rootSystem.root α H) • LinearMap.id := by
      ext x
      exact IsKilling.lie_eq_smul_of_mem_rootSpace x.property H
    have hdim : Module.finrank ℂ (Rα α) = 1 :=
      IsKilling.finrank_rootSpace_eq_one α.val (LieSubalgebra.isNonZero_coe_root α)
    rw [hd, map_smul, LinearMap.trace_id, hdim]
    simp
  have hsum := LinearMap.trace_eq_sum_trace_restrict_of_eq_biSup («N» := Rα) S hind hf
    (positiveLeviSpace Q).toSubmodule (positiveLeviSpace_iSup Q) hT
  have htrace : LinearMap.trace ℂ N A = ∑ α ∈ S, Q.C.rootSystem.root α H := by
    rw [← LinearMap.trace_conj' A E, he]
    exact hsum.trans (Finset.sum_congr rfl (fun α _ ↦ ht α))
  rw [htrace]
  unfold ProperThetaStableParabolic.rhoL
  rw [LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]

end ClassicalFPP.SectionFour
