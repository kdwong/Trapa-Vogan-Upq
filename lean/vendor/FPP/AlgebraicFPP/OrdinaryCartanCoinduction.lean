import SharedGK.Modules.Basic
import ClassicalFPP.OrdinaryInducedInfinitesimalCharacter
import ClassicalFPP.AlgebraicInductionCharacter
import ClassicalFPP.CentralShiftPolynomial

noncomputable section

open CategoryTheory ModuleCat LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct BigOperators Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 430000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction

open SectionFour
attribute [local instance] LieRing.ofAssociativeRing

universe u
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

private theorem envelopingCoinduction_lift_eq_lsmul
    {L V : Type u} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
    (p₀ : LieSubalgebra ℂ L) (d₀ : p₀ →ₗ⁅ℂ⁆ Module.End ℂ V) :
    lift (EnvelopingCoinduction.action p₀ d₀) =
      Algebra.lsmul ℂ ℂ (envelopingCoinduced p₀ d₀) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  change lift (EnvelopingCoinduction.action p₀ d₀) (ι x) =
    (Algebra.lsmul ℂ ℂ (envelopingCoinduced p₀ d₀)) (ι x)
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- Suppose that the Cartan acts on a coefficient module by a weight ξ
and that the positive radical acts trivially. A central element then acts
on coinduction by evaluation of its opposite Cartan projection at ξ. -/
theorem coinduction_character_of_cartan
    {L h V : Type u} [LieRing L] [LieAlgebra ℂ L] [LieRing h] [LieAlgebra ℂ h]
    [LieModule.IsTrivial h h] [AddCommGroup V] [Module ℂ V]
    (p uPlus : LieSubalgebra ℂ L) (d : p →ₗ⁅ℂ⁆ Module.End ℂ V)
    (i₀ : h →ₗ⁅ℂ⁆ p) (j₀ : h →ₗ⁅ℂ⁆ L) (hc : ∀ H, (i₀ H).val = j₀ H)
    (hn : ∀ x : uPlus, ∃ y : p, y.val = x.val)
    (ξ : Module.Dual ℂ h) (hwt : ∀ H v, d (i₀ H) v = ξ H • v)
    (hz : ∀ x : p, x.val ∈ uPlus → d x = 0)
    (π : Subalgebra.center ℂ (U L) →ₐ[ℂ] U h)
    (hπ : ∀ z : Subalgebra.center ℂ (U L), z.val - inc j₀ (π z) ∈
      Submodule.span ℂ {v : U L | ∃ (x : uPlus) (w : U L), v = ι (x : L) * w}) :
    HasInfinitesimalCharacter (EnvelopingCoinduction.action p d)
      ((cartanEnvelopingEvaluation ξ).comp π) := by
  let ev := cartanEnvelopingEvaluation ξ
  let j := inc (p).incl
  let i := inc i₀
  let S := {x : p | x.val ∈ uPlus}
  let R := (fun x : p ↦ (ι x : U p)) '' S
  have hEval : (lift d).comp i = (Algebra.lsmul ℂ ℂ V).comp ev := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro H
    have hι : i (ι H) = ι (i₀ H) :=
      TauCeti.UniversalEnvelopingAlgebra.map_ι ℂ i₀ H
    change lift d (i (ι H)) = Algebra.lsmul ℂ ℂ V (ev (ι H))
    rw [hι, UniversalEnvelopingAlgebra.lift_ι_apply]
    apply LinearMap.ext
    intro v
    change d (i₀ H) v = ev (ι H) • v
    rw [hwt, show ev (ι H) = ξ H from cartanEnvelopingEvaluation_ι ξ H]
  let : Module (U p) V := Module.compHom V (lift d).toRingHom
  have hi (a : U h) (v : V) : i a • v = algebraMap ℂ (U p) (ev a) • v := by
    change lift d (i a) v = lift d (algebraMap ℂ (U p) (ev a)) v
    calc
      _ = ev a • v :=
        congrArg (fun T : Module.End ℂ V ↦ T v) (DFunLike.congr_fun hEval a)
      _ = _ :=
        (congrArg (fun T : Module.End ℂ V ↦ T v) ((lift d).commutes (ev a))).symm
  have hzero (r : U p) (hr : r ∈ R) (v : V) : r • v = 0 := by
    obtain ⟨x, hx, rfl⟩ := hr
    change lift d (ι x) v = 0
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    change d x v = 0
    rw [hz x hx, LinearMap.zero_apply]
  have hji : j.comp i = inc j₀ := by
    dsimp only [i, j]
    rw [← TauCeti.UniversalEnvelopingAlgebra.map_comp]
    congr 1
    apply LieHom.ext
    intro H
    exact hc H
  have hrel (z : Subalgebra.center ℂ (U L)) :
      z.val - j (i (π z)) ∈ Submodule.span ℂ {s : U L | ∃ r ∈ R, ∃ a : U L, s = j r * a} := by
    rw [show j (i (π z)) = _ from DFunLike.congr_fun hji (π z)]
    refine (Submodule.span_mono ?_) (hπ z)
    rintro _ ⟨x, a, rfl⟩
    obtain ⟨y, he⟩ := hn x
    refine ⟨ι y, ⟨y, ?_, rfl⟩, a, ?_⟩
    · change y.val ∈ uPlus
      rw [he]
      exact x.property
    · rw [TauCeti.UniversalEnvelopingAlgebra.map_ι]
      exact congrArg (fun t : L ↦ ι t * a) he.symm
  intro z v
  change lift (EnvelopingCoinduction.action p d) z.val v = (ev (π z)) • v
  calc
    _ = (z.val : U L) • v :=
      congrArg (fun T : Module.End ℂ (envelopingCoinduced p d) ↦ T v)
        (DFunLike.congr_fun (envelopingCoinduction_lift_eq_lsmul p d) z.val)
    _ = _ := coextendScalars_central_scalar j (ModuleCat.of (U p) V) R hzero z
      (i (π z)) (ev (π z)) (hi (π z)) (hrel z) v

end ClassicalFPP.OrdinaryInduction
