import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactLieInducedModule
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

noncomputable section

open ModuleCat Langlands.RealCoveringGroups

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

/-- Lie algebra coinduction on the full enveloping-linear Hom space.
The ambient algebra acts by right multiplication on the argument. -/
abbrev envelopingCoinduced (p : LieSubalgebra ℂ g) (d : p →ₗ⁅ℂ⁆ Module.End ℂ V) :
    ModuleCat (U g) :=
  letI := Module.compHom V (UniversalEnvelopingAlgebra.lift ℂ d).toRingHom
  (coextendScalars (inc p.incl).toRingHom).obj (ModuleCat.of (U p) V)

variable {p n : LieSubalgebra ℂ g}
  (dp : p →ₗ⁅ℂ⁆ Module.End ℂ V) (dn : n →ₗ⁅ℂ⁆ Module.End ℂ V)
  (C : U g →ₗ[ℂ] Module.End ℂ V)

local instance : Module ℂ (envelopingCoinduced p dp) :=
  Module.compHom _ (algebraMap ℂ (U g))

local instance : IsScalarTower ℂ (U g) (envelopingCoinduced p dp) where
  smul_assoc c u F := by
    change (c • u) • F = algebraMap ℂ (U g) c • (u • F)
    rw [Algebra.smul_def, mul_smul]

private def coefficient (hp : ∀ (a : U p) (u : U g),
    C (inc p.incl a * u) = UniversalEnvelopingAlgebra.lift ℂ dp a * C u)
    (v : V) : envelopingCoinduced p dp := by
  letI := Module.compHom V (UniversalEnvelopingAlgebra.lift ℂ dp).toRingHom
  let W := ModuleCat.of (U p) V
  let j := (inc p.incl).toRingHom
  refine (CoextendScalars.equiv j W).symm ?_
  refine
    { toFun := fun u ↦ C u v
      map_add' := ?_
      map_smul' := ?_ }
  · intro x y
    change U g at x y
    change C ((x : U g) + (y : U g)) v = C x v + C y v
    rw [map_add, LinearMap.add_apply]
  · intro a u
    change U g at u
    change C (inc p.incl a * (u : U g)) v = UniversalEnvelopingAlgebra.lift ℂ dp a (C u v)
    rw [hp, Module.End.mul_apply]

private theorem coefficient_apply (hp : ∀ (a : U p) (u : U g),
    C (inc p.incl a * u) = UniversalEnvelopingAlgebra.lift ℂ dp a * C u)
    (v : V) (u : U g) :
    coefficient dp C hp v u = C u v := rfl

/-- The enveloping-algebra part of the comparison from opposite induction to
coinduction. The coefficient operator is evaluated against the inducing
generator before its unique extension. -/
theorem existsUnique_inducedToCoinduced
    (hp : ∀ (a : U p) (u : U g), C (inc p.incl a * u) =
      UniversalEnvelopingAlgebra.lift ℂ dp a * C u)
    (hn : ∀ (X : n) (u : U g), C (u * ι (X : g)) = C u * dn X) :
    ∃! F : compactLieInducedModule n dn →ₗ[U g] envelopingCoinduced p dp,
      ∀ (v : V) (u : U g), F (compactLieInducedGenerator n dn v) u = C u v := by
  let _ := Module.compHom V (UniversalEnvelopingAlgebra.lift ℂ dp).toRingHom
  let f : V →ₗ[ℂ] envelopingCoinduced p dp :=
    { toFun := coefficient dp C hp
      map_add' := by
        intro v w
        apply CoextendScalars.ext
        apply LinearMap.ext
        intro u
        exact (C u).map_add v w
      map_smul' := by
        intro c v
        apply CoextendScalars.ext
        apply LinearMap.ext
        intro u
        change U g at u
        change C u (c • v) = C (u * algebraMap ℂ (U g) c) v
        rw [← Algebra.commutes c u, ← Algebra.smul_def]
        exact ((C u).map_smul c v).trans (LinearMap.congr_fun (C.map_smul c u) v).symm }
  have hf (X : n) (v : V) : f (dn X v) = ι (X : g) • f v := by
    apply CoextendScalars.ext
    apply LinearMap.ext
    intro u
    change U g at u
    change C u (dn X v) = C (u * ι (X : g)) v
    rw [hn, Module.End.mul_apply]
  obtain ⟨F, hF, huniq⟩ := existsUnique_compactLieInduced_lift n dn f hf
  refine ⟨F, fun v u ↦ ?_, fun F' hF' ↦ ?_⟩
  · rw [hF]
    exact coefficient_apply dp C hp v u
  · apply huniq F'
    intro v
    apply CoextendScalars.ext
    apply LinearMap.ext
    intro u
    exact hF' v u

/-- Evaluation at the unit recovers the inducing vector for a normalized
coefficient. In particular the comparison is nonzero on every nonzero
inducing vector. -/
theorem inducedToCoinduced_generator_ne_zero
    (hC : C 1 = 1)
    {F : compactLieInducedModule n dn →ₗ[U g] envelopingCoinduced p dp}
    (hF : ∀ (v : V) (u : U g), F (compactLieInducedGenerator n dn v) u = C u v)
    {v : V} (hv : v ≠ 0) : F (compactLieInducedGenerator n dn v) ≠ 0 := by
  intro h
  have hz : (F (compactLieInducedGenerator n dn v)) (1 : U g) = 0 :=
    congrArg (fun f : envelopingCoinduced p dp ↦ f (1 : U g)) h
  have he := hF v 1
  rw [hC, Module.End.one_apply, hz] at he
  exact hv he.symm

end ClassicalFPP
