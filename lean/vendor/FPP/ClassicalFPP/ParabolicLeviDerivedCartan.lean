import ClassicalFPP.ParabolicLeviReductive
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.CartanWeightBasis

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe a g
variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "D" => Q.leviDerived
local notation "Z" => Q.leviCenter
local notation "hD" => Q.leviDerivedCartan
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi

section projections

/-- The Levi projection with kernel its center. -/
def leviDerivedProjection : Q.l →ₗ⁅ℂ⁆ D :=
  (LieHom.snd ℂ Z D).comp Q.leviCenterDerivedEquiv.symm.toLieHom

/-- The Levi projection with kernel its derived ideal. -/
def leviCenterProjection : Q.l →ₗ⁅ℂ⁆ Z :=
  (LieHom.fst ℂ Z D).comp Q.leviCenterDerivedEquiv.symm.toLieHom

theorem leviCenter_add_leviDerived (x : Q.l) :
    (Q.leviCenterProjection x : Q.l) + (Q.leviDerivedProjection x : Q.l) = x :=
  (Q.leviCenterDerivedEquiv_apply _ _).symm.trans (Q.leviCenterDerivedEquiv.apply_symm_apply x)

theorem leviDerivedProjection_incl (x : D) : Q.leviDerivedProjection (x : Q.l) = x := by
  have he : Q.leviCenterDerivedEquiv.symm (x : Q.l) = (0, x) := by
    apply Q.leviCenterDerivedEquiv.injective
    change Q.leviCenterDerivedEquiv (Q.leviCenterDerivedEquiv.symm (x : Q.l)) =
      Q.leviCenterDerivedEquiv (0, x)
    rw [Q.leviCenterDerivedEquiv.apply_symm_apply, Q.leviCenterDerivedEquiv_apply]
    simp
  exact congrArg Prod.snd he

/-- The inclusion of the derived Levi Cartan into the original ambient Cartan. -/
def leviDerivedCartanInclusion : hD →ₗ⁅ℂ⁆ Q.C.h where
  toFun x := ⟨x.val.val.val, x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {_ _} := rfl

/-- The projection of the ambient Cartan onto its part in the derived Levi. -/
def leviDerivedCartanProjection : Q.C.h →ₗ[ℂ] hD :=
  (Q.leviDerivedProjection.toLinearMap.comp (j).toLinearMap).codRestrict (hD).toSubmodule fun x ↦ by
    let : Q.leviCartan.IsCartanSubalgebra := Q.leviCartan_isCartan
    let c := Q.leviCenterProjection (j x)
    let s := Q.leviDerivedProjection (j x)
    have hc : (c : Q.l) ∈ Q.leviCartan :=
      Langlands.RootData.center_le_of_isCartanSubalgebra Q.leviCartan c.property
    have hx : j x ∈ Q.leviCartan := x.property
    have hs : (s : Q.l) = j x - (c : Q.l) := by
      rw [← Q.leviCenter_add_leviDerived (j x), add_sub_cancel_left]
    change (s : Q.l) ∈ Q.leviCartan
    rw [hs]
    exact Q.leviCartan.sub_mem hx hc

theorem leviDerivedCartanProjection_incl (x : hD) :
    Q.leviDerivedCartanProjection (Q.leviDerivedCartanInclusion x) = x := by
  apply Subtype.ext
  change Q.leviDerivedProjection ((x : D) : Q.l) = (x : D)
  exact Q.leviDerivedProjection_incl (x : D)

end projections

attribute [local instance] leviDerivedCartan_isCartan leviDerived_isKilling

private theorem liesOn_ambientCartan (x : D) (y : Q.C.h) :
    ⁅(y : 𝔤), (x.val : 𝔤)⁆ =
      ((⁅(Q.leviDerivedCartanProjection y : D), x⁆ : D).val : 𝔤) := by
  let z := Q.leviCenterProjection (j y)
  let d := Q.leviDerivedProjection (j y)
  have hz : ⁅(z : Q.l), (x : Q.l)⁆ = 0 := by
    rw [← lie_skew, (mem_maxTrivSubmodule ℂ Q.l Q.l z).mp z.property, neg_zero]
  have h : ⁅j y, (x : Q.l)⁆ = ⁅(d : Q.l), (x : Q.l)⁆ := by
    rw [← Q.leviCenter_add_leviDerived (j y), add_lie, hz, zero_add]
  change (⁅j y, (x : Q.l)⁆ : 𝔤) = (⁅(d : Q.l), (x : Q.l)⁆ : 𝔤)
  exact congrArg (fun u : Q.l ↦ (u : 𝔤)) h

/-- Each derived Levi root extends to an ambient root vanishing on the grading element. -/
theorem exists_ambientRoot_of_leviDerivedRoot (β : Q.leviDerivedCartan.root) :
    ∃ α : Q.C.h.root, (α.1 : Module.Dual ℂ Q.C.h) =
      (β.1 : Module.Dual ℂ hD).comp Q.leviDerivedCartanProjection ∧ α.1 Q.grading = 0 := by
  let ν := (β.1 : Module.Dual ℂ hD).comp Q.leviDerivedCartanProjection
  have hν : ν ≠ 0 := by
    intro hz
    apply Q.leviDerivedCartan.isNonZero_coe_root β
    funext x
    have h := LinearMap.congr_fun hz (Q.leviDerivedCartanInclusion x)
    change β.1 x = 0
    simpa only [ν, LinearMap.comp_apply, Q.leviDerivedCartanProjection_incl,
      LinearMap.zero_apply, Weight.toLinear_apply] using h
  obtain ⟨_, v, _, ht, hv, _⟩ :=
    IsKilling.exists_isSl2Triple_of_weight_isNonZero (Q.leviDerivedCartan.isNonZero_coe_root β)
  have hv0 : (v.val : 𝔤) ≠ 0 := fun h ↦ ht.e_ne_zero (Subtype.ext (Subtype.ext h))
  have hw (x : Q.C.h) : ⁅(x : 𝔤), (v.val : 𝔤)⁆ = ν x • (v.val : 𝔤) := by
    rw [Q.liesOn_ambientCartan]
    have hb := IsKilling.lie_eq_smul_of_mem_rootSpace hv (Q.leviDerivedCartanProjection x)
    change ⁅(Q.leviDerivedCartanProjection x : D), v⁆ = ν x • v at hb
    exact congrArg (fun u : D ↦ (u.val : 𝔤)) hb
  obtain ⟨α, hα⟩ := exists_root_of_nonzero_root_eigenvector Q.C.h ν hν (v.val : 𝔤) hv0 hw
  refine ⟨α, hα, (smul_eq_zero.mp ?_).resolve_right hv0⟩
  rw [show α.1 Q.grading = ν Q.grading from LinearMap.congr_fun hα Q.grading,
    ← hw, Q.grading_centralizes_levi v.val]

/-- The positive system of the derived Levi comes from the projection of the
ambient positive element to the derived Cartan. -/
def leviDerivedPositiveCartan : PositiveCartan D where
  h := hD
  positiveElement := Q.leviDerivedCartanProjection Q.C.positiveElement
  regular β := by
    obtain ⟨α, hα, _⟩ := Q.exists_ambientRoot_of_leviDerivedRoot β
    have h := LinearMap.congr_fun hα Q.C.positiveElement
    change α.1 Q.C.positiveElement = β.1 (Q.leviDerivedCartanProjection Q.C.positiveElement) at h
    rw [← h]
    exact Q.C.regular α

/-- Every ambient root vanishing on the grading element is the extension
of a root of the derived Levi. -/
theorem exists_leviDerivedRoot_of_ambientRoot (α : Q.C.h.root) (hα : α.1 Q.grading = 0) :
    ∃ β : Q.leviDerivedCartan.root, (α.1 : Module.Dual ℂ Q.C.h) =
      (β.1 : Module.Dual ℂ hD).comp Q.leviDerivedCartanProjection := by
  obtain ⟨x, hx, hx0⟩ := α.1.exists_ne_zero
  have hw (y : Q.C.h) : ⁅(y : 𝔤), x⁆ = α.1 y • x :=
    IsKilling.lie_eq_smul_of_mem_rootSpace hx y
  have hxL : x ∈ Q.l := Q.mem_levi_iff_grading_lie_eq_zero.mpr (by
    rw [hw, hα, zero_smul])
  let z : Q.l := ⟨x, hxL⟩
  have hbr : ⁅j Q.C.positiveElement, z⁆ ∈ D := by
    change ⁅j Q.C.positiveElement, z⁆ ∈ derivedSeriesOfIdeal ℂ Q.l (0 + 1) ⊤
    rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  have hz : ⁅j Q.C.positiveElement, z⁆ = α.1 Q.C.positiveElement • z :=
    Subtype.ext (hw Q.C.positiveElement)
  have hc : α.1 Q.C.positiveElement ≠ 0 := fun heq ↦ Q.C.regular α (by simp [heq])
  have hzD : z ∈ D := by
    rw [hz] at hbr
    have he := (D).smul_mem (α.1 Q.C.positiveElement)⁻¹ hbr
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at he
  let zD : D := ⟨z, hzD⟩
  let ν := (α.1 : Module.Dual ℂ Q.C.h).comp Q.leviDerivedCartanInclusion.toLinearMap
  have hνw (t : hD) : ⁅(t : D), zD⁆ = ν t • zD := by
    apply Subtype.ext
    apply Subtype.ext
    exact hw (Q.leviDerivedCartanInclusion t)
  have hνeq : (α.1 : Module.Dual ℂ Q.C.h) = ν.comp Q.leviDerivedCartanProjection := by
    ext y
    apply smul_left_injective ℂ hx0
    have he := congrArg (fun u : D ↦ (u.val : 𝔤)) (hνw (Q.leviDerivedCartanProjection y))
    exact (hw y).symm.trans ((Q.liesOn_ambientCartan zD y).trans he)
  have hν0 : ν ≠ 0 := by
    intro he
    apply Q.C.h.isNonZero_coe_root α
    funext y
    change α.1 y = 0
    have he' := LinearMap.congr_fun hνeq y
    simpa only [he, LinearMap.comp_apply, LinearMap.zero_apply, Weight.toLinear_apply] using he'
  obtain ⟨β, hβ⟩ := exists_root_of_nonzero_root_eigenvector (hD) ν hν0 zD
    (fun he ↦ hx0 (congrArg (fun u : D ↦ (u.val : 𝔤)) he)) hνw
  exact ⟨β, hβ ▸ hνeq⟩

/-- The identification of the roots of the derived Levi with the
ambient roots of grade zero. -/
def leviDerivedRootEquiv :
    Q.leviDerivedCartan.root ≃ {α : Q.C.h.root // α.1 Q.grading = 0} := by
  classical
  let f (β : Q.leviDerivedCartan.root) :=
    (Q.exists_ambientRoot_of_leviDerivedRoot β).choose
  have hf (β : Q.leviDerivedCartan.root) :=
    (Q.exists_ambientRoot_of_leviDerivedRoot β).choose_spec
  refine Equiv.ofBijective (fun β ↦ ⟨f β, (hf β).2⟩) ⟨?_, ?_⟩
  · intro β γ h
    have h' : f β = f γ := congrArg Subtype.val h
    apply Subtype.ext
    apply Weight.ext
    intro x
    have he := ((hf β).1.symm.trans
      ((congrArg (fun α : Q.C.h.root ↦ (α.1 : Module.Dual ℂ Q.C.h)) h').trans (hf γ).1))
    simpa only [LinearMap.comp_apply, Q.leviDerivedCartanProjection_incl, Weight.toLinear_apply]
      using LinearMap.congr_fun he (Q.leviDerivedCartanInclusion x)
  · intro α
    obtain ⟨β, hβ⟩ := Q.exists_leviDerivedRoot_of_ambientRoot α.val α.property
    refine ⟨β, Subtype.ext (Subtype.ext (Weight.ext fun y ↦ ?_))⟩
    exact LinearMap.congr_fun ((hf β).1.trans hβ.symm) y

theorem leviDerivedRootEquiv_weight (β : Q.leviDerivedCartan.root) :
    (((Q.leviDerivedRootEquiv β).val).1 : Module.Dual ℂ Q.C.h) =
      (β.1 : Module.Dual ℂ hD).comp Q.leviDerivedCartanProjection :=
  (Q.exists_ambientRoot_of_leviDerivedRoot β).choose_spec.1

/-- The half-sum of positive Levi roots is the pullback of the half-sum
for the derived Levi Cartan. -/
theorem rhoL_eq_leviDerivedRho_comp :
    Q.rhoL = Q.leviDerivedPositiveCartan.rho.comp Q.leviDerivedCartanProjection := by
  classical
  let e := Q.leviDerivedRootEquiv
  have he (β : Q.leviDerivedCartan.root) (x : Q.C.h) :
      (e β).val.1 x = β.1 (Q.leviDerivedCartanProjection x) :=
    LinearMap.congr_fun (Q.leviDerivedRootEquiv_weight β) x
  have hpos (β : Q.leviDerivedCartan.root) :
      Q.C.rootBase.IsPos (e β).val ↔ 0 < (β.1 (Q.leviDerivedCartanProjection Q.C.positiveElement)).re := by
    rw [Q.C.rootBase_isPos_iff, he]
  apply LinearMap.ext
  intro x
  unfold rhoL PositiveCartan.rho
  change ((1 / 2 : ℂ) • (∑ α ∈ Finset.univ.filter
      (fun α : Q.C.h.root ↦ Q.C.rootBase.IsPos α ∧ (α.1 Q.grading).re = 0),
      Q.C.rootSystem.root α)) x =
    ((1 / 2 : ℂ) • (∑ β ∈ Finset.univ.filter
      (fun β : Q.leviDerivedCartan.root ↦ 0 < (β.1 (Q.leviDerivedCartanProjection Q.C.positiveElement)).re),
      (β.1 : Module.Dual ℂ hD))) (Q.leviDerivedCartanProjection x)
  simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  apply congrArg (fun y : ℂ ↦ (1 / 2 : ℂ) • y)
  symm
  refine Finset.sum_bij
    (f := fun β : Q.leviDerivedCartan.root ↦ (β.1 : Module.Dual ℂ hD) (Q.leviDerivedCartanProjection x))
    (g := fun α : Q.C.h.root ↦ Q.C.rootSystem.root α x)
    (fun (β : Q.leviDerivedCartan.root) _ ↦ (e β).val) ?_ ?_ ?_ ?_
  · intro β hβ
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, (hpos β).mpr (Finset.mem_filter.mp hβ).2,
      by simp only [(e β).property, Complex.zero_re]⟩
  · intro β _ γ _ h
    exact e.injective (Subtype.ext h)
  · intro α hα
    have hp := (Finset.mem_filter.mp hα).2
    let a : {α : Q.C.h.root // α.1 Q.grading = 0} := ⟨α, Complex.ext hp.2 (Q.grading_real α)⟩
    have h := e.apply_symm_apply a
    refine ⟨e.symm a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpos _).mp ?_⟩,
      congrArg Subtype.val h⟩
    simpa only [h] using hp.1
  · intro β _
    exact (he β x).symm

end ClassicalFPP.ProperThetaStableParabolic
