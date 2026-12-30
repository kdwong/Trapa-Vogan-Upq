import ClassicalFPP.ParabolicDeterminantTwist
import ClassicalFPP.RetainedLieResults

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.ProperThetaStableParabolic

universe a g

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "c₀" => complexificationConjugation g₀

abbrev gradingAction : Module.End ℂ 𝔤 := LieAlgebra.ad ℂ 𝔤 (Q.grading : 𝔤)

abbrev gradingPart (S : Set ℂ) : Submodule ℂ 𝔤 :=
  ⨆ z ∈ S, Q.gradingAction.eigenspace z

set_option backward.isDefEq.respectTransparency false in
theorem gradingEigenspace_eq (z : ℂ) :
    Q.gradingAction.eigenspace z =
      ⨆ α : {α : Module.Dual ℂ Q.C.h // α Q.grading = z},
        (rootSpace Q.C.h (α.1 : Q.C.h → ℂ)).toSubmodule := by
  let V (t : ℂ) := ⨆ α : {α : Module.Dual ℂ Q.C.h // α Q.grading = t},
    (rootSpace Q.C.h (α.1 : Q.C.h → ℂ)).toSubmodule
  have hle (t : ℂ) : V t ≤ Q.gradingAction.eigenspace t := by
    refine iSup_le fun α x hx ↦ Module.End.mem_eigenspace_iff.mpr ?_
    change ⁅(Q.grading : 𝔤), x⁆ = t • x
    have h : ⁅(Q.grading : 𝔤), x⁆ = α.1 Q.grading • x :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hx Q.grading
    rw [h, α.property]
  have htop : ⨆ t, V t = ⊤ := by
    apply top_unique
    have h := congrArg LieSubmodule.toSubmodule
      (LieModule.iSup_genWeightSpace_eq_top' ℂ Q.C.h 𝔤)
    simp only [LieSubmodule.iSup_toSubmodule, LieSubmodule.top_toSubmodule] at h
    rw [← h]
    refine iSup_le fun α ↦ ?_
    exact (le_iSup (fun β : {β : Module.Dual ℂ Q.C.h // β Q.grading = α Q.grading} ↦
      (rootSpace Q.C.h (β.1 : Q.C.h → ℂ)).toSubmodule) ⟨α.toLinear, rfl⟩).trans
      (le_iSup V (α Q.grading))
  exact (congrFun ((Q.gradingAction.eigenspaces_iSupIndep.le_iff_eq_of_iSup_eq_top htop).mp hle) z).symm

theorem gradingPart_eq_rootSum (S : Set ℂ) :
    Q.gradingPart S = ⨆ α : Module.Dual ℂ Q.C.h, ⨆ (_ : α Q.grading ∈ S),
      (rootSpace Q.C.h (α : Q.C.h → ℂ)).toSubmodule := by
  simp only [gradingPart, Q.gradingEigenspace_eq]
  apply le_antisymm
  · refine iSup_le fun z ↦ iSup_le fun hz ↦ iSup_le fun α ↦ ?_
    exact le_iSup_of_le α.1 (le_iSup_of_le (α.property.symm ▸ hz) le_rfl)
  · refine iSup_le fun α ↦ iSup_le fun hα ↦ ?_
    exact le_iSup_of_le (α Q.grading) (le_iSup_of_le hα
      (le_iSup (fun β : {β : Module.Dual ℂ Q.C.h // β Q.grading = α Q.grading} ↦
        (rootSpace Q.C.h (β.1 : Q.C.h → ℂ)).toSubmodule) ⟨α, rfl⟩))

theorem radical_eq_gradingPart :
    Q.u.toSubmodule = Q.gradingPart {z | 0 < z.re} := by
  rw [Q.gradingPart_eq_rootSum]
  simp only [u, positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule, Set.mem_ofPred_eq]

theorem oppositeRadical_eq_gradingPart :
    Q.oppositeRadical.toSubmodule = Q.gradingPart {z | z.re < 0} := by
  rw [Q.gradingPart_eq_rootSum]
  simp only [oppositeRadical, positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule,
    Set.mem_ofPred_eq, map_neg, Complex.neg_re, neg_pos]

theorem levi_eq_gradingPart :
    Q.l.toSubmodule = Q.gradingPart {z | z.re = 0} := by
  rw [Q.levi_space, Q.gradingPart_eq_rootSum]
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

theorem conjugation_grading : c₀ (Q.grading : 𝔤) = -(Q.grading : 𝔤) := by
  obtain ⟨T, hT⟩ := Q.imaginary_compact
  rw [hT, complexificationConjugation_tmul, Complex.conj_I, TensorProduct.neg_tmul]

theorem conjugation_mem_gradingEigenspace {z : ℂ} {x : 𝔤}
    (hx : x ∈ Q.gradingAction.eigenspace z) : c₀ x ∈ Q.gradingAction.eigenspace (-conj z) := by
  have h := congrArg c₀ (Module.End.mem_eigenspace_iff.mp hx)
  change c₀ ⁅(Q.grading : 𝔤), x⁆ = c₀ (z • x) at h
  rw [LieHom.map_lie, Q.conjugation_grading, neg_lie, complexificationConjugation_smul] at h
  apply Module.End.mem_eigenspace_iff.mpr
  change ⁅(Q.grading : 𝔤), c₀ x⁆ = (-conj z) • c₀ x
  rw [neg_smul, ← h, neg_neg]

private theorem conjugation_mem_gradingPart {S T : Set ℂ} {x : 𝔤}
    (hST : ∀ z ∈ S, -conj z ∈ T) (hx : x ∈ Q.gradingPart S) : c₀ x ∈ Q.gradingPart T := by
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mem z x hx =>
    by_cases hz : z ∈ S
    · have he : x ∈ Q.gradingAction.eigenspace z := by simpa only [iSup_pos hz] using hx
      exact Submodule.mem_iSup_of_mem (-conj z) (Submodule.mem_iSup_of_mem (hST z hz)
        (Q.conjugation_mem_gradingEigenspace he))
    · have e : x = 0 := by simpa only [iSup_neg hz, Submodule.mem_bot] using hx
      subst x
      simp

/-- Real conjugation preserves the common Levi. -/
theorem conjugation_mem_levi {x : 𝔤} (hx : x ∈ Q.l) : c₀ x ∈ Q.l := by
  change x ∈ Q.l.toSubmodule at hx
  change c₀ x ∈ Q.l.toSubmodule
  rw [Q.levi_eq_gradingPart] at hx ⊢
  exact Q.conjugation_mem_gradingPart (fun z hz ↦ by
    change (-(conj z)).re = 0
    rw [Complex.neg_re, Complex.conj_re, show z.re = 0 from hz, neg_zero]) hx

/-- Real conjugation exchanges the positive and opposite nilradicals. -/
theorem conjugation_mem_oppositeRadical {x : 𝔤} (hx : x ∈ Q.u) : c₀ x ∈ Q.oppositeRadical := by
  change x ∈ Q.u.toSubmodule at hx
  change c₀ x ∈ Q.oppositeRadical.toSubmodule
  rw [Q.radical_eq_gradingPart] at hx
  rw [Q.oppositeRadical_eq_gradingPart]
  exact Q.conjugation_mem_gradingPart (fun z hz ↦ by
    change (-(conj z)).re < 0
    rw [Complex.neg_re, Complex.conj_re]
    exact neg_neg_of_pos hz) hx

theorem conjugation_mem_radical {x : 𝔤} (hx : x ∈ Q.oppositeRadical) : c₀ x ∈ Q.u := by
  change x ∈ Q.oppositeRadical.toSubmodule at hx
  change c₀ x ∈ Q.u.toSubmodule
  rw [Q.oppositeRadical_eq_gradingPart] at hx
  rw [Q.radical_eq_gradingPart]
  exact Q.conjugation_mem_gradingPart (fun z hz ↦ by
    change 0 < (-(conj z)).re
    rw [Complex.neg_re, Complex.conj_re]
    exact neg_pos.mpr hz) hx

/-- Conjugation of the complex Levi, as a conjugate-linear endomorphism. -/
def leviConjugation : Q.l →ₛₗ[starRingEnd ℂ] Q.l where
  toFun x := ⟨c₀ (x : 𝔤), Q.conjugation_mem_levi x.property⟩
  map_add' x y := Subtype.ext (map_add c₀ (x : 𝔤) (y : 𝔤))
  map_smul' r x := Subtype.ext (complexificationConjugation_smul g₀ r x)

theorem leviConjugation_involutive (x : Q.l) : Q.leviConjugation (Q.leviConjugation x) = x :=
  Subtype.ext (complexificationConjugation_involutive g₀ x)

theorem conjugation_mem_parabolic {x : 𝔤} (hx : x ∈ Q.oppositeParabolic) : c₀ x ∈ Q.q := by
  obtain ⟨y, z, e⟩ := Q.exists_opposite_split ⟨x, hx⟩
  change x = (y : 𝔤) + (z : 𝔤) at e
  rw [e, map_add]
  exact Q.q.add_mem (Q.levi_le_parabolic (Q.conjugation_mem_levi y.property))
    (Q.radical_le_parabolic (Q.conjugation_mem_radical z.property))

/-- Projection onto the common Levi commutes with conjugation between the
two opposite parabolics. -/
theorem projection_conjugation (x : Q.oppositeParabolic) :
    Q.projection ⟨c₀ (x : 𝔤), Q.conjugation_mem_parabolic x.property⟩ =
      Q.leviConjugation (Q.oppositeLeviProjection x) := by
  obtain ⟨y, z, e⟩ := Q.exists_opposite_split x
  rw [Q.oppositeLeviProjection_apply x y z e]
  let Y := LieSubalgebra.inclusion Q.levi_le_parabolic (Q.leviConjugation y)
  let Z : Q.q := ⟨c₀ (z : 𝔤), Q.radical_le_parabolic (Q.conjugation_mem_radical z.property)⟩
  have h : (⟨c₀ (x : 𝔤), Q.conjugation_mem_parabolic x.property⟩ : Q.q) = Y + Z := by
    apply Subtype.ext
    change c₀ (x : 𝔤) = c₀ (y : 𝔤) + c₀ (z : 𝔤)
    rw [e, map_add]
  rw [h, map_add, show Q.projection Y = Q.leviConjugation y from Q.projection_levis _,
    (Q.projection_kernel Z).mpr (Q.conjugation_mem_radical z.property), add_zero]

end ClassicalFPP.ProperThetaStableParabolic
