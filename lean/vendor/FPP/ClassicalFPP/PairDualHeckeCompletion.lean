import ClassicalFPP.CompactDualCompletion
import ClassicalFPP.RegularRestrictionCompletion
import ClassicalFPP.PairHeckeCompact
import ClassicalFPP.PairHeckeEquivariant
import ClassicalFPP.PairHeckeLocalUnits
import ClassicalFPP.PairRestrictedDualFunctor

noncomputable section

open WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct DirectSum RingTheory.LinearMap

namespace ClassicalFPP.PairHecke

universe u

variable {C ι g : Type u} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "R" => (CompactHecke.algebra D : Type _)
local notation "A" => algebra D hD hfin P hP
local notation "i" => compactInclusion D hD hfin P hP
local notation "e" => CompactHecke.localUnit D hD
local notation "a" => action D hD hfin hP
local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)

theorem compactInclusion_rightUnit (k : A) :
    ∃ s, ∀ t, s ⊆ t → k * i (e t) = k := by
  obtain ⟨s, hs⟩ := rightEnvelopingQuotient_eq_mul D hD hfin P hP (1 : UniversalEnvelopingAlgebra ℂ g) k
  refine ⟨s, fun t ht ↦ ?_⟩
  exact (hs t ht).symm.trans (rightEnvelopingQuotient_one D hD hfin P hP k)

theorem action_compactInclusion (X : Representations.{u} P) :
    (a X).comp i = CompactHecke.compactComoduleAction D X.coaction := by
  apply NonUnitalAlgHom.ext
  intro f
  apply LinearMap.ext
  intro v
  exact pairAction_compact_apply D hD hfin hP X f v

variable (X : Representations.{u} P)

local notation "RHomA" => BalancedTensor.intertwiners (X := A) (Y := X.V) (NonUnitalAlgHom.lmul ℂ A) (a X)
local notation "RHomR" => BalancedTensor.intertwiners (X := R) (Y := X.V) (NonUnitalAlgHom.lmul ℂ R)
  (CompactHecke.compactComoduleAction D (Representations.coaction X))

private abbrev rawCompactRestrictionEquiv := BalancedTensor.regularRestrictionEquiv
  (a X) i e (CompactHecke.localUnit_mul_of_subset D hD)
  (CompactHecke.compactRegular_rightUnit D hD) (compactInclusion_rightUnit D hD hfin hP)

private theorem compactRestrictionTarget_eq :
    BalancedTensor.intertwiners (X := R) (Y := X.V) (NonUnitalAlgHom.lmul ℂ R) ((a X).comp i) = RHomR :=
  congrArg (fun b : R →ₙₐ[ℂ] Module.End ℂ X.V ↦
    BalancedTensor.intertwiners (X := R) (Y := X.V) (NonUnitalAlgHom.lmul ℂ R) b)
      (action_compactInclusion D hD hfin hP X)

/-- Regular-module homomorphisms on the pair Hecke algebra are determined by their
restrictions to the compact Hecke algebra. -/
def regularCompactRestrictionEquiv : RHomA ≃ₗ[ℂ] RHomR :=
  (rawCompactRestrictionEquiv D hD hfin hP X).trans
    (LinearEquiv.ofEq _ _ (compactRestrictionTarget_eq D hD hfin hP X))

@[simp] theorem regularCompactRestrictionEquiv_apply (F : RHomA) (f : R) :
    (regularCompactRestrictionEquiv D hD hfin hP X F).val f = F.val (i f) := by
  let E := rawCompactRestrictionEquiv D hD hfin hP X
  let J := LinearEquiv.ofEq _ _ (compactRestrictionTarget_eq D hD hfin hP X)
  have h := LinearEquiv.coe_ofEq_apply (compactRestrictionTarget_eq D hD hfin hP X) (E F)
  change (J (E F)).val f = F.val (i f)
  have he := BalancedTensor.regularRestrictionEquiv_apply (a X) i e
    (CompactHecke.localUnit_mul_of_subset D hD) (CompactHecke.compactRegular_rightUnit D hD)
    (compactInclusion_rightUnit D hD hfin hP) F f
  exact (LinearMap.congr_fun h f).trans he

@[simp] theorem regularCompactRestrictionEquiv_symm_apply (F : RHomR) (f : R) :
    ((regularCompactRestrictionEquiv D hD hfin hP X).symm F).val (i f) = F.val f := by
  let E := regularCompactRestrictionEquiv D hD hfin hP X
  exact (regularCompactRestrictionEquiv_apply D hD hfin hP X (E.symm F) f).symm.trans
    (congrArg (fun G : RHomR ↦ G.val f) (E.apply_symm_apply F))

variable (hC : AlgebraicPointsSeparate C)

local notation "Xdual" => Representations.restrictedDualModule X hC hP
local notation "aDual" => a Xdual
local notation "FHom" => BalancedTensor.intertwiners (X := A) (Y := Langlands.HarishChandra.GK.V Xdual) (NonUnitalAlgHom.lmul ℂ A) aDual

private theorem dualCompactTarget_eq :
    BalancedTensor.intertwiners (X := R) (Y := RestrictedDual X.coaction hC)
      (NonUnitalAlgHom.lmul ℂ R) (CompactHecke.compactComoduleAction D (restrictedDualCoaction X.coaction hC)) =
    BalancedTensor.intertwiners (X := R) (Y := Langlands.HarishChandra.GK.V Xdual)
      (NonUnitalAlgHom.lmul ℂ R) (CompactHecke.compactComoduleAction D (Representations.coaction Xdual)) := by
  rw [Representations.restrictedDualModule_coaction] <;> rfl

private def throughEqualSubmodules {U V M : Type u}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup M] [Module ℂ M] {S T : Submodule ℂ M}
    (E₀ : U ≃ₗ[ℂ] S) (f : V ≃ₗ[ℂ] T) (h : S = T) : U ≃ₗ[ℂ] V :=
  (E₀.trans (LinearEquiv.ofEq S T h)).trans f.symm

/-- The regular-module completion of the rational dual of an algebraic joint module
has the full linear dual as its underlying vector space. -/
def pairDualHeckeCompletionEquiv : Module.Dual ℂ X.V ≃ₗ[ℂ] FHom :=
  let E := CompactHecke.compactDualCompletionEquiv D hD hfin X.coaction hC
  let G := regularCompactRestrictionEquiv D hD hfin hP Xdual
  throughEqualSubmodules E G (dualCompactTarget_eq D hP X hC)

@[simp] theorem pairDualHeckeCompletionEquiv_evaluation (φ : Module.Dual ℂ X.V) (f : R) :
    restrictedDualEvaluation X.coaction hC
      ((pairDualHeckeCompletionEquiv D hD hfin hP X hC φ).val (i f)) =
    CompactHecke.fullDualAction X.coaction (f : C⋆) φ := by
  let E := CompactHecke.compactDualCompletionEquiv D hD hfin X.coaction hC
  let J := LinearEquiv.ofEq _ _ (dualCompactTarget_eq D hP X hC)
  have he := LinearEquiv.coe_ofEq_apply (dualCompactTarget_eq D hP X hC) (E φ)
  exact (congrArg (restrictedDualEvaluation X.coaction hC)
    ((regularCompactRestrictionEquiv_symm_apply D hD hfin hP Xdual (J (E φ)) f).trans
      (LinearMap.congr_fun he f))).trans
    (CompactHecke.compactDualCompletionEquiv_evaluation D hD hfin X.coaction hC φ f)

end ClassicalFPP.PairHecke
