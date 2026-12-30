import SharedGK.Modules.Basic
import ClassicalFPP.RelativePBWInductionEmbedding

/-! Extension of an inducing-coefficient map from the intersection of
the compact and parabolic Lie algebras. -/

noncomputable section

open Langlands.RealCoveringGroups TauCeti.UniversalEnvelopingAlgebra

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction

attribute [local instance] LieRing.ofAssociativeRing

variable {g V W : Type*} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ

/-- The inclusion of the intersection into the compact Lie algebra,
when the intersection is taken inside the parabolic Lie algebra. -/
def parabolicCompactIntersectionInclusion (p k : LieSubalgebra ℂ g) :
    k.comap p.incl →ₗ⁅ℂ⁆ k where
  toLinearMap := (p.incl.comp (k.comap p.incl).incl).toLinearMap.codRestrict k.toSubmodule
    (fun x ↦ x.property)
  map_lie' := by intros; rfl

/-- Restrict the enveloping induction of a compact Lie module to the
parabolic Lie algebra. A map from its inducing vectors that intertwines
the intersection of the two Lie algebras has a unique parabolic-linear
extension. -/
theorem existsUnique_parabolicLift_of_sup_eq_top
    (p k : LieSubalgebra ℂ g) (hspan : p.toSubmodule ⊔ k.toSubmodule = ⊤)
    (b : k →ₗ⁅ℂ⁆ Module.End ℂ V) (d : p →ₗ⁅ℂ⁆ Module.End ℂ W) (φ : V →ₗ[ℂ] W)
    (hφ : ∀ (X : k.comap p.incl) v,
      φ (b (parabolicCompactIntersectionInclusion p k X) v) = d X.val (φ v)) :
    ∃! F : compactLieInducedModule k b →ₗ[ℂ] W,
      (∀ v, F (compactLieInducedGenerator k b v) = φ v) ∧
      ∀ (u : U p) x, F (inc p.incl u • x) = ρ d u (F x) := by
  let J := k.comap p.incl
  let i := parabolicCompactIntersectionInclusion p k
  let _ : Module (U p) W := Module.compHom W (ρ d).toRingHom
  let _ : IsScalarTower ℂ (U p) W := IsScalarTower.of_algebraMap_smul (by
    intro c v
    change ρ d (algebraMap ℂ (U p) c) v = c • v
    rw [(ρ d).commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply])
  have hspan' : k.toSubmodule ⊔ p.toSubmodule = ⊤ := (sup_comm _ _).trans hspan
  obtain ⟨N, M, hN, hM, f, hf⟩ := exists_relativePBWComplements k p hspan'
  have hi : p.incl.comp J.incl = k.incl.comp i := by
    apply LieHom.ext
    intro x
    rfl
  obtain ⟨E, hgen, hact⟩ := exists_relativePBWInductionEquiv k J p.incl i hi b N M hN hM f hf
  let j := compactLieInducedGenerator k b
  let j' := compactLieInducedGenerator J (b.comp i)
  have hE (v : V) : E (j' v) = j v := by
    simpa only [map_one, one_smul] using hgen (1 : U p) v
  obtain ⟨L, hL, huniq⟩ := existsUnique_compactLieInduced_lift J (b.comp i) φ (by
    intro X v
    change φ (b (i X) v) = ρ d (UniversalEnvelopingAlgebra.ι ℂ X.val) (φ v)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    exact hφ X v)
  let F := (L.restrictScalars ℂ).comp E.symm.toLinearMap
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro v
    change L (E.symm (j v)) = φ v
    rw [← hE, E.symm_apply_apply, hL]
  · intro u x
    change L (E.symm (inc p.incl u • x)) = ρ d u (L (E.symm x))
    have he : E.symm (inc p.incl u • x) = u • E.symm x := by
      apply E.injective
      rw [E.apply_symm_apply, hact, E.apply_symm_apply]
    rw [he]
    exact L.map_smul u (E.symm x)
  · intro G hG
    let G' : compactLieInducedModule J (b.comp i) →ₗ[U p] W :=
      { toFun := fun x ↦ G (E x)
        map_add' := fun x y ↦ by rw [map_add, map_add]
        map_smul' := fun u x ↦ by
          change G (E (u • x)) = ρ d u (G (E x))
          rw [hact, hG.2] }
    have hG' : G' = L := huniq G' (fun v ↦ by
      change G (E (j' v)) = φ v
      rw [hE, hG.1])
    apply LinearMap.ext
    intro x
    change G x = L (E.symm x)
    simpa only [G', LinearMap.coe_mk, AddHom.coe_mk, E.apply_symm_apply] using
      LinearMap.congr_fun hG' (E.symm x)

end ClassicalFPP.OrdinaryInduction
