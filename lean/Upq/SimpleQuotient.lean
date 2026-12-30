import Upq.CompactPairing
import Upq.Connected
import ClassicalFPP.PairCategory
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.MaximalSubmodule
import SharedGK.Subquotients.Subquotients

/-! # Simple quotients and generation by a compact line -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule CategoryTheory
open scoped TensorProduct
namespace Upq
open Upq.Compact

variable {p q : ℕ}

namespace UnitaryPair
variable (G : UnitaryPair p q) (T : Representations.{0} G.pair)

def StableLie (W : Submodule ℂ T.V) : Prop := ∀ Z : G.g, ∀ v ∈ W, T.action Z v ∈ W

/-- A simple quotient of the given algebraic Harish–Chandra module. -/
structure SimpleQuotient where
  Y : Representations.{0} G.pair
  hc : Y.IsHarishChandra
  simple : Y.IsIrreducible
  projection : T ⟶ Y
  onto : Function.Surjective (Representations.linearMap projection)

namespace SimpleQuotient
variable {G T} (Q : G.SimpleQuotient T)

abbrev map := Representations.linearMap Q.projection

theorem lie (Z : G.g) (v : T.V) : Q.map (T.action Z v) = Q.Y.action Z (Q.map v) :=
  (Representations.morphism_intertwines Q.projection).1 Z v

theorem compact (k : (ℂ ⊗[ℝ] G.A₀) →ₐ[ℂ] ℂ) (v : T.V) :
    Q.map (atPoint k T.coaction v) = atPoint k Q.Y.coaction (Q.map v) := by
  let := T.coaction
  let := Q.Y.coaction
  exact (atPoint_natural k _
    (Representations.toComoduleHom (Representations.morphism_intertwines Q.projection)).map_coact v).symm

end SimpleQuotient

open Langlands.HarishChandra

/-- A proper Lie-stable subspace is killed by a simple quotient of the pair.
Connectedness gives stability under the compact group. The ascending chain
condition for the joint action gives a maximal proper submodule containing it. -/
theorem simpleQuotient (hc : T.IsHarishChandra) (W : Submodule ℂ T.V)
    (hs : G.StableLie T W) (hp : W ≠ ⊤) :
    ∃ Y : G.SimpleQuotient T, W ≤ LinearMap.ker Y.map := by
  let := G.algebraic.pair.finite
  have hn := joint_noetherian T.compactAction hc.2.2
  rw [T.joint_eq] at hn
  let S := Aq.CompactProduct.jointSubspace G W hs
  have hs' : S ≠ ⊤ := fun e ↦ hp (congrArg Subrepresentation.toSubmodule e)
  have := isCoatomic_of_orderTop_gt_wellFounded hn
  obtain ⟨M,hM,hw⟩ := (eq_top_or_exists_le_coatom S).resolve_left hs'
  let Y : Representations.{0} G.pair := GK.quotient (X := T) M
  let f : T ⟶ Y := GK.projection (X := T) M
  have ho : Function.Surjective (Representations.linearMap f) := M.toSubmodule.mkQ_surjective
  have hk : f.hom.hom.ker _ _ = M := by
    ext v
    exact Submodule.Quotient.mk_eq_zero M.toSubmodule
  have := irreducible_of_coatom f.hom.hom ho (hk.symm ▸ hM)
  have hi : Y.IsIrreducible := by
    let := Y.coaction
    refine ⟨IsSimpleModule.nontrivial (MonoidAlgebra ℂ (FreeMonoid (G.algebraic.K ⊕ G.g)))
      Y.obj.ρ.asModule,fun N hN ↦ ?_⟩
    exact (eq_bot_or_eq_top (Aq.CompactProduct.jointSubspace G (X := Y) N.toSubmodule hN)).imp
      (fun e ↦ TauCeti.Subcomodule.toSubmodule_eq_bot.mp (congrArg Subrepresentation.toSubmodule e))
      (fun e ↦ TauCeti.Subcomodule.toSubmodule_eq_top.mp (congrArg Subrepresentation.toSubmodule e))
  have hy := Representations.harishChandra_of_simple_subquotient hi
    (M := T) ⟨T, 𝟙 _, f, Function.injective_id, ho⟩ (T.admissible hc)
  refine ⟨⟨Y, hy, hi, f, ho⟩, fun x hx ↦ ?_⟩
  exact (Submodule.Quotient.mk_eq_zero M.toSubmodule).mpr (hw hx)

theorem simpleQuotient_of_nontrivial (hc : T.IsHarishChandra) (hn : Nontrivial T.V) :
    Nonempty (G.SimpleQuotient T) := by
  obtain ⟨Y,_⟩ := G.simpleQuotient T hc ⊥
    (by intro Z v hv; rw [Submodule.mem_bot] at hv ⊢; rw [hv,map_zero]) bot_ne_top
  exact ⟨Y⟩

end UnitaryPair

namespace UnitaryPair
variable {G : UnitaryPair p q} {T : Representations.{0} G.pair} {μ : Dominant p q}

theorem occurs_of_surjective {X : Representations.{0} G.pair} {f : T.V →ₗ[ℂ] X.V}
    (hf : T.Intertwines X f) (hs : Function.Surjective f) (h : G.Occurs X μ) :
    G.Occurs T μ := by
  let := T.coaction
  let := X.coaction
  let := (G.rep μ).action
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,rfl⟩ := postcompose_surjective G.algebraic.linearReductivity
    (Representations.toComoduleHom hf) hs a
  exact ⟨b,fun hb ↦ ha (show f.comp b.toLinearMap = 0 by rw [hb,LinearMap.comp_zero])⟩

namespace SimpleQuotient
variable (Y : G.SimpleQuotient T)

theorem intertwines : Intertwines (G.units T) (G.units Y.Y) Y.map :=
  fun _ v ↦ Y.lie _ v

theorem ker_stable : G.StableLie T (LinearMap.ker Y.map) := by
  intro Z v hv
  rw [LinearMap.mem_ker, Y.lie, LinearMap.mem_ker.mp hv, map_zero]

theorem lift_highest {x : Y.Y.V} (hx : x ∈ G.hw Y.Y μ) :
    ∃ v ∈ G.hw T μ, Y.map v = x := by
  obtain ⟨L,hl,he⟩ := G.compactSection Y.projection Y.onto
  exact ⟨L x,hl.map_highest hx,he x⟩

theorem occurs (_hc : T.IsHarishChandra) (h : G.Occurs Y.Y μ) : G.Occurs T μ :=
  occurs_of_surjective (Representations.morphism_intertwines Y.projection) Y.onto h

theorem survives (hμ : G.Occurs Y.Y μ)
    (hl : Module.finrank ℂ (G.hw T μ) = 1)
    {v : T.V} (hv : v ∈ G.hw T μ) (hv0 : v ≠ 0) : Y.map v ≠ 0 := by
  obtain ⟨x,hx,hne⟩ := (G.occurs_iff_highest _ Y.hc μ).mp hμ
  obtain ⟨w,hw,rfl⟩ := Y.lift_highest hx
  let z : G.hw T μ := ⟨v,hv⟩
  have hz : z ≠ 0 := fun he ↦ hv0 (congrArg Subtype.val he)
  obtain ⟨c,hc'⟩ := (finrank_eq_one_iff_of_nonzero' z hz).mp hl ⟨w,hw⟩
  have he : w = c • v := congrArg Subtype.val hc'.symm
  intro h
  rw [he, map_smul, h, smul_zero] at hne
  exact hne rfl

end SimpleQuotient

theorem generated_by_line (hc : T.IsHarishChandra)
    (hs : ∀ Y : G.SimpleQuotient T, G.Occurs Y.Y μ)
    (hl : Module.finrank ℂ (G.hw T μ) = 1) {v : T.V} (hv : v ∈ G.hw T μ) (h0 : v ≠ 0)
    {W : Submodule ℂ T.V} (hst : G.StableLie T W) (hw : v ∈ W) : W = ⊤ := by
  by_contra h
  obtain ⟨Y,hy⟩ := G.simpleQuotient T hc W hst h
  exact Y.survives (hs Y) hl hv h0 (hy hw)

end UnitaryPair
end Upq
