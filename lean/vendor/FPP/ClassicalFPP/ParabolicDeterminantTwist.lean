import ClassicalFPP.OppositeParabolicRoots
import ClassicalFPP.ParabolicNormalization

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀

theorem radical_le_parabolic : Q.u ≤ Q.q := by
  change Q.u.toSubmodule ≤ Q.q.toSubmodule
  rw [Q.parabolic_eq_nonnegative_submodule]
  simp only [u, positiveRootSubalgebra, nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule]
  exact iSup_le fun α ↦ iSup_le fun hα ↦ le_iSup_of_le α (le_iSup_of_le hα.le le_rfl)

private theorem trace_radicalAction_bracket (X Y : Q.q) :
    LinearMap.trace ℂ Q.u (Q.radicalAction ⁅X, Y⁆) = 0 := by
  rw [LieHom.map_lie, LinearMap.trace_lie]

set_option backward.isDefEq.respectTransparency false in
/-- Each positive root space consists of commutators with the grading element.
Consequently the differential of the nilradical determinant vanishes there. -/
theorem trace_radicalAction_eq_zero (Y : Q.q) (hY : (Y : 𝔤) ∈ Q.u) :
    LinearMap.trace ℂ Q.u (Q.radicalAction Y) = 0 := by
  let j := LieSubalgebra.inclusion Q.radical_le_parabolic
  let t := ((LinearMap.trace ℂ Q.u).comp Q.radicalAction.toLinearMap).comp j.toLinearMap
  let H := LieSubalgebra.inclusion (Q.cartan_le_levi.trans Q.levi_le_parabolic) Q.grading
  have ht (x : 𝔤) (hx : x ∈ Q.u) : t ⟨x, hx⟩ = 0 := by
    change x ∈ ⨆ α : Module.Dual ℂ Q.C.h, ⨆ (_ : 0 < (α Q.grading).re),
      rootSpace Q.C.h (α : Q.C.h → ℂ) at hx
    induction hx using LieSubmodule.iSup_induction' with
    | zero => exact t.map_zero
    | add x y hx hy htx hty =>
      change t ((⟨x, hx⟩ : Q.u) + ⟨y, hy⟩) = 0
      rw [map_add, htx, hty, add_zero]
    | mem α x hx =>
      by_cases hα : 0 < (α Q.grading).re
      · have hr : x ∈ rootSpace Q.C.h (α : Q.C.h → ℂ) := by simpa only [iSup_pos hα] using hx
        let y : Q.u := ⟨x, LieSubmodule.mem_iSup_of_mem α hx⟩
        have hb : ⁅H, j y⁆ = α Q.grading • j y := by
          apply Subtype.ext
          exact IsKilling.lie_eq_smul_of_mem_rootSpace hr Q.grading
        have hz := Q.trace_radicalAction_bracket H (j y)
        rw [hb, map_smul, map_smul, smul_eq_mul] at hz
        exact (mul_eq_zero.mp hz).resolve_left (fun he ↦ by simp [he] at hα)
      · have hx0 : x = 0 := by simpa only [iSup_neg hα, LieSubmodule.mem_bot] using hx
        subst x
        exact t.map_zero
  exact ht _ hY

/-- The differential of the nilradical determinant factors through the Levi
projection. -/
theorem trace_radicalAction_eq_trace_levi (Y : Q.q) :
    LinearMap.trace ℂ Q.u (Q.radicalAction Y) =
      LinearMap.trace ℂ Q.u (Q.radicalAction (LieSubalgebra.inclusion Q.levi_le_parabolic
        (Q.projection Y))) := by
  let Yl := LieSubalgebra.inclusion Q.levi_le_parabolic (Q.projection Y)
  have h : Q.projection (Y - Yl) = 0 := by
    rw [map_sub, Q.projection_levis, sub_self]
  have hz := Q.trace_radicalAction_eq_zero (Y - Yl) ((Q.projection_kernel _).mp h)
  rw [map_sub, map_sub] at hz
  exact sub_eq_zero.mp hz

theorem coact_inclusion {V W G C : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup G] [Module ℂ G] [AddCommGroup C] [Module ℂ C]
    (aV : V →ₗ[ℂ] V ⊗[ℂ] C) (aW : W →ₗ[ℂ] W ⊗[ℂ] C)
    (aG : G →ₗ[ℂ] G ⊗[ℂ] C) (f : V →ₗ[ℂ] W) (i : W →ₗ[ℂ] G)
    (hi : Function.Injective i)
    (hV : ((i.comp f).rTensor C).comp aV = aG.comp (i.comp f))
    (hW : (i.rTensor C).comp aW = aG.comp i) :
    (f.rTensor C).comp aV = aW.comp f := by
  apply LinearMap.ext
  intro v
  apply Module.Flat.rTensor_preserves_injective_linearMap i hi
  have e := calc
    (i.rTensor C).comp ((f.rTensor C).comp aV) = ((i.comp f).rTensor C).comp aV := by
      rw [LinearMap.rTensor_comp]
      rfl
    _ = aG.comp (i.comp f) := hV
    _ = (i.rTensor C).comp (aW.comp f) :=
      congrArg (fun t : W →ₗ[ℂ] G ⊗[ℂ] C ↦ t.comp f) hW.symm
  exact LinearMap.congr_fun e v

/-- The parabolic Levi projection is equivariant for the rational compact
Levi action, since the Levi and nilradical carry the restricted coaction. -/
theorem projection_rational :
    (Q.projection.toLinearMap.rTensor B).comp Q.parabolicPair.adjoint.coact =
      Q.leviPair.adjoint.coact.comp Q.projection.toLinearMap := by
  let j := (LieSubalgebra.inclusion Q.levi_le_parabolic).toLinearMap
  let k := (LieSubalgebra.inclusion Q.radical_le_parabolic).toLinearMap
  let p := Q.projection.toLinearMap
  let i := Q.q.incl.toLinearMap
  have hL : (j.rTensor B).comp Q.leviPair.adjoint.coact =
      Q.parabolicPair.adjoint.coact.comp j :=
    coact_inclusion _ _ Q.ambientPair.adjoint.coact j i Subtype.val_injective
      Q.levi_adjoint Q.parabolic_adjoint
  have hN : (k.rTensor B).comp Q.radicalCoaction.coact =
      Q.parabolicPair.adjoint.coact.comp k :=
    coact_inclusion _ _ Q.ambientPair.adjoint.coact k i Subtype.val_injective
      Q.radical_adjoint Q.parabolic_adjoint
  have hj (T : Q.l) : p (j T) = T := Q.projection_levis T
  have hpL : p.comp j = LinearMap.id := LinearMap.ext hj
  have hk (x : Q.u) : p (k x) = 0 := (Q.projection_kernel (k x)).mpr x.property
  have hpN : p.comp k = 0 := LinearMap.ext hk
  apply LinearMap.ext
  intro Y
  let L := p Y
  let N : Q.u := ⟨(Y - j L : Q.q), (Q.projection_kernel (Y - j L)).mp
    (by change p (Y - j L) = 0; rw [map_sub, hj, sub_self])⟩
  have hY : Y = j L + k N := by
    change Y = j L + (Y - j L)
    abel
  have h1 := LinearMap.congr_fun hL L
  have h2 := LinearMap.congr_fun hN N
  change (p.rTensor B) (Q.parabolicPair.adjoint.coact Y) = Q.leviPair.adjoint.coact (p Y)
  simp only [LinearMap.comp_apply] at h1 h2
  rw [hY, map_add, map_add, ← h1, ← h2, map_add,
    ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply, hpL, hpN]
  simp only [LinearMap.rTensor_id_apply, LinearMap.rTensor_zero, LinearMap.zero_apply,
    add_zero, hk, hj]

variable {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The Levi action twisted by the differential of the determinant of the
original nilradical. The same twist is used for both parabolics. -/
def leviDeterminantTwist (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V) : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V :=
  let adN := Q.radicalAction.comp (LieSubalgebra.inclusion Q.levi_le_parabolic)
  normalizedInducingAction σ adN (parabolicHalfTrace adN) (parabolicHalfTrace_lie adN)

theorem leviDeterminantTwist_apply (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V) (X : Q.l) (v : V) :
    Q.leviDeterminantTwist σ X v = σ X v +
      LinearMap.trace ℂ Q.u (Q.radicalAction (LieSubalgebra.inclusion Q.levi_le_parabolic X)) • v := by
  let z := LinearMap.trace ℂ Q.u (Q.radicalAction (LieSubalgebra.inclusion Q.levi_le_parabolic X))
  change σ X v + ((1 / 2 : ℂ) * z + (1 / 2 : ℂ) * z) • v = σ X v + z • v
  congr 2
  ring

theorem IsNormalizedInflation.exists_intertwines_leviDeterminantTwist [Q.ambientPair.Presentation]
    {Z : Representations.{v} Q.leviPair} {Zsharp : Representations.{v} Q.parabolicPair}
    (h : Q.IsNormalizedInflation Z Zsharp) :
    ∃ e : Z.V ≃ₗ[ℂ] Zsharp.V, ∀ Y v,
      Zsharp.action Y (e v) = e (Q.leviDeterminantTwist Z.action (Q.projection Y) v) := by
  obtain ⟨e, he, _⟩ := h
  refine ⟨e, fun Y v ↦ ?_⟩
  rw [he, Q.leviDeterminantTwist_apply, Q.trace_radicalAction_eq_trace_levi Y]

end ClassicalFPP.ProperThetaStableParabolic
