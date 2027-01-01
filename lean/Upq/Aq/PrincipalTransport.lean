import Upq.Aq.PrincipalCompact
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.SubmoduleLieGeneration

/-! # Transport to the compact space by Frobenius reciprocity -/

noncomputable section
open ClassicalFPP Equiv Finset
open scoped ComplexConjugate TensorProduct Classical
namespace Upq.Aq.Pf.Isotropic
open Angular Chamber
variable {p n h : ℕ} {G : UnitaryPair p n} {σ : Perm (Fin n)}
    {γ : Weight n} {ν : Fin n → ℝ} {T M N : Representations.{0} G.pair}

open RationalComodule Representations
variable {a : Axes p n} {τ : Perm (Fin n)} {μ : Fin n → ℝ}
  (H : Induced a σ (lineAction (p-n) σ γ ν) M)
  (J : Induced a τ (lineAction (p-n) τ γ μ) N)

open Langlands.RealCoveringGroups Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The representation at a single parameter, with its compact action
identified with the compact action of the reference module. -/
structure Action (M : Representations.{0} G.pair) where
  lie : G.g →ₗ⁅ℂ⁆ Module.End ℂ M.V
  compatible : G.pair.Compatible M.coaction lie
  finite : IsFinitelyGeneratedLieAction lie

include J in
theorem Induced.action (hn : N.IsHarishChandra) :
    ∃ d : Action M, ∀ i j, level τ i ≤ level τ j → ∀ v,
      H.ev (d.lie (Axial.root a G i j) v) = lineAction (p-n) τ γ μ i j (H.ev v) := by
  obtain ⟨e,he,hf⟩ := H.compact_equivalence J
  let d := (e.symm.conjAlgEquiv ℂ).toAlgHom.toLieHom.comp N.action
  have hd (Z : G.g) (v : M.V) : e (d Z v) = N.action Z (e v) := by
    change e (e.symm (N.action Z (e v))) = _
    exact e.apply_symm_apply _
  have hk : ∀ k v, e (G.algebraic.action M.coaction k v) = G.algebraic.action N.coaction k (e v) := by
    apply (G.algebraic.colinear_iff M.coaction N.coaction e.toLinearMap).mp
    apply G.colinear
    intro ij v
    simpa only [Compact.diagonalUnits,← G.agreement M _ _ ij.property,
      ← G.agreement N _ _ ij.property] using he ij v
  have hc : G.pair.Compatible M.coaction d := by
    have full : G.algebraic.pair.group.Dense (MonoidHom.id _) :=
      fun _ _ h ↦ G.algebraic.pair.group.separates h
    exact N.compatible.of_subquotient M.compatible.1 full e.toLinearMap e.injective
      LinearMap.id Function.surjective_id
      (fun k v ↦ ⟨_,(hk k v).symm,rfl⟩) (fun Z v ↦ ⟨_,(hd Z v).symm,rfl⟩)
  let _ := G.algebraic.pair.finite
  have hfg := lie_generation_of_embedding (σ := d) (N.isHarishChandra_iff.mp hn).1
    e.toLinearMap e.injective hd
  refine ⟨⟨d,hc,hfg⟩,fun i j hij v ↦ ?_⟩
  have ev (w : M.V) : H.ev w = J.ev (e w) := DFunLike.congr_fun hf.symm _
  rw [ev,ev]
  change J.ev (e (d _ v)) = _
  rw [hd]
  exact J.covariant i j hij _

end Upq.Aq.Pf.Isotropic
end
