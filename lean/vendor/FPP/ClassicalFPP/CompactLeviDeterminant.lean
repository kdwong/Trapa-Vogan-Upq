import ClassicalFPP.PairedQuotientDeterminant
import ClassicalFPP.ParabolicDeterminantAdjoint
import ClassicalFPP.ParabolicCompactGrading
import ClassicalFPP.CartanCompactKillingForm
import ClassicalFPP.CompactLeviTangentDimension
import ClassicalFPP.RelativeExteriorPair
import ClassicalFPP.RationalTopExteriorDeterminant

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
  ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "Coord" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "κ" => killingForm ℂ 𝔤
local notation "U" => Q.compactRadicalSubspace
local notation "O" => Q.compactOppositeRadicalSubspace
local notation "L" => Q.compactLeviSubspace

private abbrev compactRadicalKillingPairing : O →ₗ[ℂ] Module.Dual ℂ U :=
  (κ).compl₁₂ (P.k.incl.toLinearMap.comp (O).subtype) (P.k.incl.toLinearMap.comp (U).subtype)

private theorem compactRadicalKillingPairing_injective :
    Function.Injective Q.compactRadicalKillingPairing := by
  apply LinearMap.ker_eq_bot.mp
  refine le_antisymm ?_ bot_le
  intro v hv
  rw [Submodule.mem_bot]
  apply Subtype.ext
  apply P.compactKillingForm_separating
  intro y
  have hsum : y ∈ L ⊔ (U ⊔ O) := by
    rw [Q.compactLeviRadicalDecomposition.2.sup_eq_top]
    trivial
  obtain ⟨l, hl, x, hx, rfl⟩ := Submodule.mem_sup.mp hsum
  obtain ⟨u, hu, o, ho, rfl⟩ := Submodule.mem_sup.mp hx
  let z : 𝔤 := ((v : P.k) : 𝔤)
  have hzl : κ z (l : 𝔤) = 0 := by
    apply Q.killingForm_opposite_oppositeParabolic v.property
    change (l : 𝔤) ∈ Q.l.toSubmodule ⊔ Q.oppositeRadical.toSubmodule
    exact (show Q.l.toSubmodule ≤ Q.l.toSubmodule ⊔ Q.oppositeRadical.toSubmodule from le_sup_left) hl
  have hzu : κ z (u : 𝔤) = 0 := by
    have he := LinearMap.congr_fun (LinearMap.mem_ker.mp hv) (⟨u, hu⟩ : U)
    exact he
  have hzo : κ z (o : 𝔤) = 0 := by
    apply Q.killingForm_opposite_oppositeParabolic v.property
    change (o : 𝔤) ∈ Q.l.toSubmodule ⊔ Q.oppositeRadical.toSubmodule
    exact (show Q.oppositeRadical.toSubmodule ≤ Q.l.toSubmodule ⊔ Q.oppositeRadical.toSubmodule from le_sup_right) ho
  change κ z ((l : 𝔤) + ((u : 𝔤) + (o : 𝔤))) = 0
  rw [map_add, map_add, hzl, hzu, hzo, add_zero, add_zero]

private theorem compactRadicalKillingPairing_finrank :
    Module.finrank ℂ O = Module.finrank ℂ (Module.Dual ℂ U) := by
  have h (S : Submodule ℂ 𝔤) :
      Module.finrank ℂ (S.comap P.k.toSubmodule.subtype) = Module.finrank ℂ (S ⊓ P.k.toSubmodule : Submodule ℂ 𝔤) := by
    have hcomap : (S ⊓ P.k.toSubmodule).comap P.k.toSubmodule.subtype =
        S.comap P.k.toSubmodule.subtype := by
      ext x
      exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, x.property⟩⟩
    rw [← hcomap]
    exact (Submodule.comapSubtypeEquivOfLe
      (p := S ⊓ P.k.toSubmodule) (q := P.k.toSubmodule) inf_le_right).finrank_eq
  rw [Subspace.dual_finrank_eq]
  calc
    _ = Module.finrank ℂ (Q.oppositeRadical ⊓ P.k : LieSubalgebra ℂ 𝔤) :=
      h Q.oppositeRadical.toSubmodule
    _ = Q.degree := Q.finrank_compact_oppositeRadical
    _ = _ := (h Q.u.toSubmodule).symm

private def compactRadicalPerfectPairing : O ≃ₗ[ℂ] Module.Dual ℂ U :=
  Q.compactRadicalKillingPairing.linearEquivOfInjective
    Q.compactRadicalKillingPairing_injective Q.compactRadicalKillingPairing_finrank

private theorem compactLevi_atPoint_gradingPart (p : B →ₐ[ℂ] ℂ) (S : Set ℂ)
    {x : 𝔤} (hx : x ∈ Q.gradingPart S) :
    atPoint p Q.ambientPair.adjoint x ∈ Q.gradingPart S := by
  let _ := Q.ambientPair.adjoint
  let E := Q.compactLevi_gradingPart S
  let _ := TauCeti.Subcomodule.instComodule E
  let i := TauCeti.Subcomodule.subtype E
  have hE : E.toSubmodule = Q.gradingPart S := Q.compactLevi_gradingPart_toSubmodule S
  let v : E := ⟨x, show x ∈ E.toSubmodule from hE.symm ▸ hx⟩
  change atPoint p Q.ambientPair.adjoint (i.toLinearMap v) ∈ Q.gradingPart S
  rw [atPoint_natural p i.toLinearMap i.map_coact, ← hE]
  exact (atPoint p (TauCeti.Subcomodule.instComodule E) v).property

variable (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "H" => Q.compactLeviTangent hC
local notation "Pm" => Q.compactLieAtLeviGroup hC
local notation "Qm" => Q.compactLeviTangentPair hC hB
local notation "hP" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "c" => quotientAdjointComodule (H) (Pm) (Qm) hi hB

set_option maxHeartbeats 750000 in
/-- Every complex point of the compact Levi acts with determinant one on the
quotient of the compact Lie algebra by its differentiated compact Levi. -/
theorem compactLevi_quotient_det_atPoint (p : B →ₐ[ℂ] ℂ) :
    (atPoint p (c)).det = 1 := by
  let a := (atPointLieEquiv p (Pm).adjoint hP).toLinearEquiv
  have hc (x : P.k) : a x = atPoint p (Pm).adjoint x :=
    atPointLieEquiv_apply p (Pm).adjoint hP x
  have ha (x : P.k) : ((a x : P.k) : 𝔤) = atPoint p Q.ambientPair.adjoint (x : 𝔤) :=
    (congrArg Subtype.val (hc x)).trans
      (atPoint_natural p P.k.incl.toLinearMap (Q.compactLieAtLeviGroup_adjoint hC) x).symm
  have hL : (H).toSubmodule ≤ (H).toSubmodule.comap a.toLinearMap := by
    intro x hx
    change a x ∈ (H).toSubmodule
    rw [hc]
    exact atPoint_subpair_stable (H) (Pm) (Qm) hi p x hx
  have hU : U ≤ (U).comap a.toLinearMap := by
    intro x hx
    change ((x : P.k) : 𝔤) ∈ Q.u.toSubmodule at hx
    change ((a x : P.k) : 𝔤) ∈ Q.u.toSubmodule
    rw [Q.radical_eq_gradingPart] at hx
    rw [ha, Q.radical_eq_gradingPart]
    exact Q.compactLevi_atPoint_gradingPart p _ hx
  have hO : O ≤ (O).comap a.toLinearMap := by
    intro x hx
    change ((x : P.k) : 𝔤) ∈ Q.oppositeRadical.toSubmodule at hx
    change ((a x : P.k) : 𝔤) ∈ Q.oppositeRadical.toSubmodule
    rw [Q.oppositeRadical_eq_gradingPart] at hx
    rw [ha, Q.oppositeRadical_eq_gradingPart]
    exact Q.compactLevi_atPoint_gradingPart p _ hx
  have hBilinear (v : O) (u : U) :
      Q.compactRadicalPerfectPairing (a.toLinearMap.restrict hO v) (a.toLinearMap.restrict hU u) =
        Q.compactRadicalPerfectPairing v u := by
    change κ ((a (v : P.k) : P.k) : 𝔤) ((a (u : P.k) : P.k) : 𝔤) = κ (v : 𝔤) (u : 𝔤)
    rw [ha, ha]
    simpa only [atPointLieEquiv_apply] using
      killingForm_of_equiv_apply (atPointLieEquiv p Q.ambientPair.adjoint Q.ambient_preservesBracket)
        (v : 𝔤) (u : 𝔤)
  have hcompl : IsCompl (H).toSubmodule (U ⊔ O) := by
    rw [Q.compactLeviTangent_toSubmodule hC]
    exact Q.compactLeviRadicalDecomposition.2
  have he : atPoint p (c) = (H).toSubmodule.mapQ (H).toSubmodule a.toLinearMap hL := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (H).toSubmodule.mkQ_surjective x
    exact (atPoint_quotientAdjoint (H) (Pm) (Qm) hi hB p y).trans
      (congrArg (H).toSubmodule.mkQ (hc y).symm)
  rw [he]
  exact det_quotient_eq_one_of_perfectPairing (H).toSubmodule U O
    Q.compactLeviRadicalDecomposition.1 hcompl Q.compactRadicalPerfectPairing a hL hU hO hBilinear

/-- The dual determinant line of the compact Levi quotient has trivial coaction. -/
theorem compactLevi_quotient_topDual_coact
    (ω : Module.Dual ℂ
      (⋀[ℂ]^(Module.finrank ℂ (P.k ⧸ (H).toSubmodule)) (P.k ⧸ (H).toSubmodule))) :
    (exteriorPowerDualComodule (c) hB (Module.finrank ℂ (P.k ⧸ (H).toSubmodule))).coact ω =
      ω ⊗ₜ[ℂ] (1 : B) :=
  topExteriorDualCoact_eq_tmul_one (c) hB (Q.compactLevi_quotient_det_atPoint hC hB) ω

/-- The actual compact opposite nilradical is the dual of the compact positive nilradical via the Killing form. -/
def compactRadicalKillingEquiv : O ≃ₗ[ℂ] Module.Dual ℂ U := Q.compactRadicalPerfectPairing

@[simp] theorem compactRadicalKillingEquiv_apply (o : O) (u : U) :
    Q.compactRadicalKillingEquiv o u = κ (o : 𝔤) (u : 𝔤) := rfl

/-- Compact Levi points preserve every sum of grading eigenspaces. -/
theorem compactLevi_atPoint_mem_gradingPart (p : B →ₐ[ℂ] ℂ) (S : Set ℂ)
    {x : 𝔤} (hx : x ∈ Q.gradingPart S) :
    atPoint p Q.ambientPair.adjoint x ∈ Q.gradingPart S :=
  Q.compactLevi_atPoint_gradingPart p S hx

end ClassicalFPP.ProperThetaStableParabolic
