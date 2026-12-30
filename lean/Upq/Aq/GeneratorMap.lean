import SharedGK.RationalRepresentations.Reductivity
import Upq.Aq.Acyclic
import Upq.Aq.Postcomposition

/-! # Finiteness and generation in the standard relative resolution -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule CategoryTheory
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {C B g : Type} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates C g} {M : GKCoordinates B g}
open Representations
open Langlands.RealCoveringGroups RationalInduction LieCochain
namespace SplitPair
variable (S : SplitPair P M) (H : LieSubalgebra ℂ g)

theorem bracket_lower (x y : g) : S.b.lie ⁅S.b.lie x,y⁆ = ⁅S.b.lie x,y⁆ := by
  simpa only [S.a.lie.map_lie,S.ab,zero_lie,zero_add] using S.add ⁅S.b.lie x,y⁆

theorem lower_stable {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (x : g) (v : V) (hv : v ∈ actionInvariantSubmodule (ρ.comp S.b.lie).toLinearMap) :
    ρ x v ∈ actionInvariantSubmodule (ρ.comp S.b.lie).toLinearMap := by
  refine (mem_actionInvariantSubmodule _ _).mpr fun y ↦ ?_
  have h : ρ (S.b.lie ⁅S.b.lie y,x⁆) v = 0 := (mem_actionInvariantSubmodule _ _).mp hv _
  rw [S.bracket_lower,ρ.map_lie,LieRing.of_associative_ring_bracket,
    LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
    show ρ (S.b.lie y) v = 0 from (mem_actionInvariantSubmodule _ _).mp hv y,map_zero,sub_zero] at h
  exact h

section
variable (hb : ∀ x, S.b.lie x ∈ H)

theorem quotient_vanish (x : g) : quotientAdjointLieHom H ⟨S.b.lie x,hb x⟩ = 0 := by
  apply LinearMap.ext
  intro v
  obtain ⟨y,rfl⟩ := H.toSubmodule.mkQ_surjective v
  change Submodule.Quotient.mk ⁅S.b.lie x,y⁆ = (0 : g ⧸ H.toSubmodule)
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [← S.bracket_lower x y]
  exact hb _

theorem exterior_vanish (n : ℕ) (x : g) : relativeExteriorAction H n ⟨S.b.lie x,hb x⟩ = 0 := by
  rw [relativeExteriorAction,LieHom.comp_apply,S.quotient_vanish H hb,map_zero]

end

variable [Rm : M.Presentation] (Q : GKCoordinates B H) [Q.Presentation]

section
variable (Z : Representations.{0} Q)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = M.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp Q.inclusion = M.inclusion)
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "Ind" => pairModule H M Q Z Rm.preservesBracket hi hinc Rm.adjoint_differential
local notation "ιZ" => compactLieInducedGenerator H Z.action

theorem finite_generators [FiniteDimensional ℂ Z.V] :
    FiniteGenerators (Ind) := by
  let b := Module.finBasis ℂ Z.V
  refine ⟨_,inferInstance,fun i ↦ ιZ (b i),?_⟩
  intro Y f h e
  apply pairInduced_hom_ext H M Q Z Rm.preservesBracket hi hinc Rm.adjoint_differential
  have he : (linearMap f).comp (ιZ) = (linearMap h).comp (ιZ) := b.ext e
  exact LinearMap.congr_fun he

theorem induced_top (hb : ∀ x, S.b.lie x ∈ H) (hz : ∀ x v, Z.action ⟨S.b.lie x,hb x⟩ v = 0) :
    S.TopOnly (Ind) := by
  let ρ := RationalInduction.action H Z.action
  let T := actionInvariantSubmodule (ρ.comp S.b.lie).toLinearMap
  have gen (z) : ιZ z ∈ T := by
    refine (mem_actionInvariantSubmodule (ρ.comp S.b.lie).toLinearMap (ιZ z)).mpr fun x ↦ ?_
    exact (compactLieInducedGenerator_intertwines H Z.action ⟨_,hb x⟩ z).trans
      ((congrArg (ιZ) (hz x z)).trans (map_zero _))
  have all (v : compactLieInducedModule H Z.action) : v ∈ T := by
    have hv : v ∈ Submodule.span U (Set.range (ιZ)) := by
      rw [compactLieInducedGenerator_span]
      exact Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem _ h => obtain ⟨z,rfl⟩ := h; exact gen z
    | zero => exact T.zero_mem
    | add x y _ _ hx hy => exact T.add_mem hx hy
    | smul u w _ hw =>
      exact TauCeti.UniversalEnvelopingAlgebra.smul_mem_of_forall_ι_smul_mem (P := T)
        (fun x t ht ↦ S.lower_stable ρ x t ht) u w hw
  exact fun x v ↦ (mem_actionInvariantSubmodule (ρ.comp S.b.lie).toLinearMap v).mp (all v) x
end

section
/-! ## The relative resolution satisfies the conditions for transgression -/

variable (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = M.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp Q.inclusion = M.inclusion)
  (hQ : Function.Surjective Q.inclusion)
  (hb : ∀ x, S.b.lie x ∈ H)

variable [FiniteDimensional ℂ g]
local notation "Λ" => relativeExteriorGKModule H M Q Rm.preservesBracket hi Rm.separates hinc Rm.adjoint_differential
local notation "K" => relativePairProjectiveResolution H M Q Rm.preservesBracket hi Rm.separates hinc Rm.adjoint_differential hQ Rm.linearReductivity

def standard : S.Source where
  j := K
  finite n := by
    let Z := (Λ) n
    let : FiniteDimensional ℂ Z.V := inferInstanceAs (FiniteDimensional ℂ (⋀[ℂ]^n (g ⧸ H.toSubmodule)))
    exact finite_generators H Q Z hi hinc
  upper n := S.induced_top H Q ((Λ) n) hi hinc hb
    (fun x v ↦ LinearMap.congr_fun (S.exterior_vanish H hb n x) v)
end

end SplitPair
end Upq.Aq

end
