import ClassicalFPP.ParabolicLeviDerivedCartan

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe a g

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

attribute [local instance] leviDerived_isKilling leviDerivedCartan_isCartan

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "h" => Q.C.h
local notation "H" => Q.C.positiveElement
local notation "D" => Q.leviDerived
local notation "hD" => Q.leviDerivedCartan
local notation "p" => positiveRootSubalgebra h H
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi

private theorem root_pos_of_mem_positive {χ : Weight ℂ h 𝔤} {x : 𝔤} (hx : x ≠ 0)
    (hxr : x ∈ rootSpace h χ) (hxp : x ∈ p) : 0 < (χ H).re := by
  by_contra hn
  let f : Module.Dual ℂ h → LieSubmodule ℂ h 𝔤 :=
    fun a ↦ rootSpace h (a : h → ℂ)
  let S : Set (Module.Dual ℂ h) := {a | 0 < (a H).re}
  have hi : iSupIndep f :=
    (iSupIndep_genWeightSpace (M := 𝔤) (L := h) (R := ℂ)).comp
      (fun a b he ↦ DFunLike.coe_injective he)
  have hdis := hi.disjoint_biSup (x := χ.toLinear) (y := S) (show χ.toLinear ∉ S from hn)
  have hd : Disjoint (f χ.toLinear).toSubmodule (⨆ a ∈ S, f a).toSubmodule :=
    LieSubmodule.disjoint_toSubmodule.mpr hdis
  exact hx (Submodule.disjoint_def.mp hd x hxr hxp)

/-- The positive subalgebra of the Levi for the specified ambient positive system. -/
abbrev leviPositiveRootSubalgebra : LieSubalgebra ℂ Q.l := (p).comap Q.l.incl

/-- The positive subalgebra of the derived Levi for the induced positive system. -/
abbrev leviDerivedPositiveRootSubalgebra : LieSubalgebra ℂ D :=
  positiveRootSubalgebra hD (Q.leviDerivedCartanProjection H)

set_option maxHeartbeats 650000 in
private theorem levi_weightVector_proj (χ : Weight ℂ h 𝔤) (x : Q.l)
    (hx0 : (x : 𝔤) ≠ 0) (hxr : (x : 𝔤) ∈ rootSpace h χ) (hc : 0 < (χ H).re) :
    Q.leviCenterProjection x = 0 ∧
      Q.leviDerivedProjection x ∈ Q.leviDerivedPositiveRootSubalgebra := by
  have hw (t : h) : ⁅(j t), x⁆ = χ t • x :=
    Subtype.ext (IsKilling.lie_eq_smul_of_mem_rootSpace hxr t)
  have hχ : χ.IsNonZero := by
    intro he
    have hh : χ H = 0 := congrFun he H
    rw [hh, Complex.zero_re] at hc
    exact (lt_irrefl _ hc)
  let α : Q.C.h.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩
  have hgrade : α.1 Q.grading = 0 :=
    (smul_eq_zero.mp ((IsKilling.lie_eq_smul_of_mem_rootSpace hxr Q.grading).symm.trans
      (Q.grading_centralizes_levi x))).resolve_right hx0
  let β := Q.leviDerivedRootEquiv.symm ⟨α, hgrade⟩
  have hβ := Q.leviDerivedRootEquiv_weight β
  have heα : Q.leviDerivedRootEquiv β = ⟨α, hgrade⟩ := Q.leviDerivedRootEquiv.apply_symm_apply _
  rw [heα] at hβ
  have he (t : h) : χ t = β.1 (Q.leviDerivedCartanProjection t) :=
    LinearMap.congr_fun hβ t
  constructor
  · have hz := congrArg Q.leviCenterProjection (hw H)
    rw [LieHom.map_lie, LieModule.IsTrivial.trivial, map_smul] at hz
    exact (smul_eq_zero.mp hz.symm).resolve_left (fun e ↦ by
      rw [e, Complex.zero_re] at hc
      exact (lt_irrefl _ hc))
  · have hp : 0 < (β.1 (Q.leviDerivedCartanProjection H)).re := by rwa [← he]
    have hmem : Q.leviDerivedProjection x ∈ rootSpace hD β.1 := by
      apply weightSpace_le_genWeightSpace
      rw [mem_weightSpace]
      intro t
      have ht := congrArg Q.leviDerivedProjection (hw (Q.leviDerivedCartanInclusion t))
      rw [LieHom.map_lie, map_smul, he] at ht
      change ⁅(Q.leviDerivedCartanProjection (Q.leviDerivedCartanInclusion t) : D),
        Q.leviDerivedProjection x⁆ =
        β.1 (Q.leviDerivedCartanProjection (Q.leviDerivedCartanInclusion t)) •
          Q.leviDerivedProjection x at ht
      rw [Q.leviDerivedCartanProjection_incl] at ht
      exact ht
    change Q.leviDerivedProjection x ∈
      ⨆ a : Module.Dual ℂ hD, ⨆ (_ : 0 < (a (Q.leviDerivedCartanProjection H)).re),
        rootSpace hD (a : hD → ℂ)
    exact LieSubmodule.mem_iSup_of_mem (β.1 : Module.Dual ℂ hD)
      (LieSubmodule.mem_iSup_of_mem hp hmem)

set_option maxHeartbeats 650000 in
/-- The positive Levi root subalgebra has zero central projection and lands
in the positive subalgebra of the derived Levi. -/
theorem leviPositiveRootSubalgebra_projections (x : Q.leviPositiveRootSubalgebra) :
    Q.leviCenterProjection (x : Q.l) = 0 ∧
      Q.leviDerivedProjection (x : Q.l) ∈ Q.leviDerivedPositiveRootSubalgebra := by
  let T : LieSubmodule ℂ h 𝔤 :=
    { toSubmodule := Q.l.toSubmodule ⊓ (p).toSubmodule
      lie_mem := by
        intro y x hx
        refine ⟨Q.l.lie_mem (Q.cartan_le_levi y.property) hx.1, ?_⟩
        exact (⨆ a : Module.Dual ℂ h, ⨆ (_ : 0 < (a H).re), rootSpace h (a : h → ℂ)).lie_mem hx.2 }
  let inclusion := Q.l.incl.toLinearMap.comp (D).incl.toLinearMap
  let R := Q.leviDerivedPositiveRootSubalgebra.toSubmodule.map inclusion
  have hle : T.toSubmodule ≤ R := by
    rw [congrArg LieSubmodule.toSubmodule (eq_iSup_inf_genWeightSpace (N := T)),
      LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun χ u hu ↦ ?_
    change (u ∈ Q.l ∧ u ∈ p) ∧ u ∈ rootSpace h χ at hu
    by_cases hu0 : u = 0
    · rw [hu0]
      exact R.zero_mem
    · let uL : Q.l := ⟨u, hu.1.1⟩
      obtain ⟨hZ, hDerived⟩ := Q.levi_weightVector_proj χ uL hu0 hu.2
        (Q.root_pos_of_mem_positive hu0 hu.2 hu.1.2)
      have he := Q.leviCenter_add_leviDerived uL
      rw [hZ] at he
      simp only [ZeroMemClass.coe_zero, zero_add] at he
      exact ⟨Q.leviDerivedProjection uL, hDerived, congrArg (fun u : Q.l ↦ (u : 𝔤)) he⟩
  obtain ⟨y, hy, he⟩ := hle (show ((x : Q.l) : 𝔤) ∈ T.toSubmodule from
    ⟨(x : Q.l).property, x.property⟩)
  have hyx : (y : Q.l) = (x : Q.l) := Subtype.ext he
  have hy0 : Q.leviCenterProjection (y : Q.l) = 0 := by
    have hEq : Q.leviCenterDerivedEquiv.symm (y : Q.l) = (0, y) := by
      apply Q.leviCenterDerivedEquiv.injective
      change Q.leviCenterDerivedEquiv (Q.leviCenterDerivedEquiv.symm (y : Q.l)) =
        Q.leviCenterDerivedEquiv (0, y)
      rw [Q.leviCenterDerivedEquiv.apply_symm_apply, Q.leviCenterDerivedEquiv_apply]
      simp
    exact congrArg Prod.fst hEq
  rw [← hyx, hy0, Q.leviDerivedProjection_incl]
  exact ⟨rfl, hy⟩

end ClassicalFPP.ProperThetaStableParabolic
