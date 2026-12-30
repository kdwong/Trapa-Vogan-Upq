import ClassicalFPP.AlgebraicInductionCharacter
import ClassicalFPP.EnvelopingAdjunction
import ClassicalFPP.CentralShiftPolynomial

/-! Infinitesimal characters from Cartan coefficients of the inducing representation. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.EnvelopingCoinduction

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    [AddCommGroup V] [Module ℂ V]
    (p : LieSubalgebra ℂ g) (d : p →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ

/-- Evaluation of one Cartan coefficient on enveloping coinduction.
The coefficient kills the action of the positive roots and is an
eigenfunctional for the Cartan, with weight $\lambda+\rho$. -/
theorem central_coefficient_of_cartan_functional
    (C : PositiveCartan g)
    (hh : C.h ≤ p) (hn : positiveRootSubalgebra C.h C.positiveElement ≤ p)
    (lam : Module.Dual ℂ C.h) (f : V →ₗ[ℂ] ℂ)
    (hweight : ∀ x : C.h, ∀ v, f (d (LieSubalgebra.inclusion hh x) v) = (lam + C.rho) x * f v)
    (hzero : ∀ x : positiveRootSubalgebra C.h C.positiveElement, ∀ v,
      f (d (LieSubalgebra.inclusion hn x) v) = 0)
    (F : envelopingCoinduced p d) (u : U g) (z : C.Center) :
    f (F (u * z.val)) = C.centralCharacter lam z * f (F u) := by
  let e := inc (LieSubalgebra.inclusion hh)
  let ev := cartanEnvelopingEvaluation (lam + C.rho)
  have hCartan (a : U C.h) (v : V) : f (ρ d (e a) v) = ev a * f v := by
    induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
    | «ι» x =>
      simpa only [e, ev, TauCeti.UniversalEnvelopingAlgebra.map_ι,
        UniversalEnvelopingAlgebra.lift_ι_apply, cartanEnvelopingEvaluation_ι] using hweight x v
    | algebraMap c =>
      rw [e.commutes, (ρ d).commutes, ev.commutes, Algebra.algebraMap_self_apply]
      exact f.map_smul c v
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_mul]
    | mul a b ha hb => simp only [map_mul, Module.End.mul_apply, ha, hb, mul_assoc]
  let L : U g →ₗ[ℂ] ℂ :=
    { toFun := fun a ↦ f (F a)
      map_add' := by
        intro a b
        let : Module (U p) V := Module.compHom V (ρ d).toRingHom
        have h := (ModuleCat.CoextendScalars.equiv (inc p.incl).toRingHom (ModuleCat.of (U p) V) F).map_add a b
        exact (congrArg f h).trans (map_add f _ _)
      map_smul' := by
        intro c a
        change f (F (c • a)) = c * f (F a)
        rw [Algebra.smul_def, ← (inc p.incl).commutes, eval_mul, (ρ d).commutes]
        exact f.map_smul c (F a) }
  have hker : Submodule.span ℂ
      {v : U g | ∃ x : positiveRootSubalgebra C.h C.positiveElement, ∃ y : U g,
        v = ι (x : g) * y} ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, y, rfl⟩
    apply LinearMap.mem_ker.mpr
    change f (F (ι (x : g) * y)) = 0
    have he : inc p.incl (ι (LieSubalgebra.inclusion hn x)) = ι (x : g) :=
      TauCeti.UniversalEnvelopingAlgebra.map_ι ℂ p.incl _
    rw [← he, eval_mul, UniversalEnvelopingAlgebra.lift_ι_apply]
    exact hzero x (F y)
  have hp := (existsUnique_opposite_harishChandra_projection_positive
    C.h C.positiveElement C.regular).exists.choose_spec z
  change (z : U g) - inc C.h.incl (C.oppositeProjection z) ∈ _ at hp
  have hm : ((z : U g) - inc C.h.incl (C.oppositeProjection z)) * u ∈ L.ker := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨x, a, rfl⟩
      exact hker (show (ι (x : g) * a) * u ∈ _ by
        rw [mul_assoc]
        exact Submodule.subset_span ⟨x, a * u, rfl⟩)
    · rw [zero_mul]; exact L.ker.zero_mem
    · intro a b _ _ ha hb
      rw [add_mul]
      exact L.ker.add_mem ha hb
    · intro c a _ ha
      rw [smul_mul_assoc]
      exact L.ker.smul_mem c ha
  have he := LinearMap.mem_ker.mp hm
  rw [sub_mul, map_sub, sub_eq_zero] at he
  rw [Subalgebra.mem_center_iff.mp z.property u]
  have hi : (inc p.incl).comp e = inc C.h.incl :=
    TauCeti.UniversalEnvelopingAlgebra.map_incl_comp_map_inclusion ℂ hh
  change f (F (z.val * u)) = f (F (inc C.h.incl (C.oppositeProjection z) * u)) at he
  rw [he, ← DFunLike.congr_fun hi (C.oppositeProjection z), AlgHom.comp_apply, eval_mul, hCartan]
  rfl

/-- A family of Cartan eigenfunctionals that separates the inducing
representation after its enveloping translates determines the full
infinitesimal character of the actual enveloping coinduction. -/
theorem hasInfinitesimalCharacter_of_cartan_functionals
    {I : Type*} (C : I → PositiveCartan g) (lam : ∀ i, Module.Dual ℂ (C i).h)
    (hh : ∀ i, (C i).h ≤ p)
    (hn : ∀ i, positiveRootSubalgebra (C i).h (C i).positiveElement ≤ p)
    (f : I → V →ₗ[ℂ] ℂ)
    (hweight : ∀ i (x : (C i).h) v,
      f i (d (LieSubalgebra.inclusion (hh i) x) v) = (lam i + (C i).rho) x * f i v)
    (hzero : ∀ i (x : positiveRootSubalgebra (C i).h (C i).positiveElement) v,
      f i (d (LieSubalgebra.inclusion (hn i) x) v) = 0)
    (χ : Subalgebra.center ℂ (U g) →ₐ[ℂ] ℂ)
    (hχ : ∀ i, (C i).centralCharacter (lam i) = χ)
    (hsep : ∀ v, (∀ i a, f i (ρ d a v) = 0) → v = 0) :
    HasInfinitesimalCharacter (action p d) χ := by
  let H := envelopingCoinduced p d
  have hact : ρ (action p d) = Algebra.lsmul ℂ ℂ H := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change ρ (action p d) (ι x) = Algebra.lsmul ℂ ℂ H (ι x)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  intro z F
  rw [hact]
  let : Module (U p) V := Module.compHom V (ρ d).toRingHom
  apply ModuleCat.CoextendScalars.ext
  apply LinearMap.ext
  intro u
  change U g at u
  change F (u * z.val) = F (u * algebraMap ℂ (U g) (χ z))
  apply sub_eq_zero.mp
  apply hsep
  intro i a
  rw [LinearMap.map_sub, map_sub]
  rw [← eval_mul p d F, ← eval_mul p d F, ← mul_assoc, ← mul_assoc]
  have hf := central_coefficient_of_cartan_functional p d (C i) (hh i) (hn i) (lam i) (f i)
    (hweight i) (hzero i) F (inc p.incl a * u) z
  rw [hχ i] at hf
  let u₀ := inc p.incl a * u
  change f i (F (u₀ * z.val)) - f i (F (u₀ * algebraMap ℂ (U g) (χ z))) = 0
  rw [hf, ← Algebra.commutes (χ z) u₀, ← (inc p.incl).commutes,
    eval_mul p d F (algebraMap ℂ (U p) (χ z)) u₀, (ρ d).commutes,
    Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
    Module.End.one_apply, map_smul, smul_eq_mul, sub_self]

end ClassicalFPP.EnvelopingCoinduction

