import ClassicalFPP.LieRestrictionInduction
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactLieInducedPBW
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

noncomputable section

open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.RationalInduction

attribute [local instance 100] LieRing.ofAssociativeRing

open Representations

universe u

variable {B g : Type u} [CommRing B] [Bialgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)

local notation "F" => lieInductionFunctor H P Q hP hi hinc hder

set_option maxHeartbeats 700000 in
/-- Lie induction at fixed compact group preserves monomorphisms by relative
Poincaré–Birkhoff–Witt coordinates. -/
theorem lieInduction_preservesMonomorphisms : (F).PreservesMonomorphisms := by
  classical
  constructor
  intro Z W f hf
  let _ := hf
  obtain ⟨N, hN⟩ := H.toSubmodule.exists_isCompl
  let I := Module.Free.ChooseBasisIndex ℂ N
  let J := Module.Free.ChooseBasisIndex ℂ H
  let b := Module.Free.chooseBasis ℂ N
  let e := Module.Free.chooseBasis ℂ H
  let _ : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let _ : LinearOrder J := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨E, hE, _⟩ := exists_compactLieInduced_PBW_equiv H Z.action N hN.symm b e
  obtain ⟨G, hG, _⟩ := exists_compactLieInduced_PBW_equiv H W.action N hN.symm b e
  let L : compactLieInducedModule H Z.action →ₗ[ℂ] compactLieInducedModule H W.action :=
    linearMap ((F).map f)
  have hL := TauCeti.UniversalEnvelopingAlgebra.map_smul_of_map_ι_smul L
    (fun x v ↦ (morphism_intertwines ((F).map f)).1 x v)
  let A := Finsupp.mapRange.linearMap (α := I →₀ ℕ) (linearMap f)
  have hA : (G.toLinearMap.comp L).comp E.symm.toLinearMap = A := by
    apply Finsupp.lhom_ext
    intro α v
    let m := TauCeti.UniversalEnvelopingAlgebra.pbwMonomial ℂ g
      (fun i ↦ (b i : g)) (α.toMultiset.sort (· ≤ ·))
    have hE' : E.symm (Finsupp.single α v) = m • compactLieInducedGenerator H Z.action v :=
      E.symm_apply_eq.mpr (hE α v).symm
    have hmap : L (compactLieInducedGenerator H Z.action v) =
        compactLieInducedGenerator H W.action (linearMap f v) :=
      lieInduction_map_generator H P Q hP hi hinc hder f v
    change G (L (E.symm (Finsupp.single α v))) = A (Finsupp.single α v)
    rw [hE', hL, hmap, hG]
    simp [A, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
  have hcoord (t : compactLieInducedModule H Z.action) : G (L t) = A (E t) := by
    have h := LinearMap.congr_fun hA (E t)
    change G (L (E.symm (E t))) = A (E t) at h
    rw [E.symm_apply_apply] at h
    exact h
  apply mono_of_injective
  intro x y h
  apply E.injective
  ext α
  apply injective_of_mono f
  have he := (hcoord x).symm.trans ((congrArg G h).trans (hcoord y))
  exact DFunLike.congr_fun he α

include hP hder in
/-- Restricting the Lie algebra while keeping the compact group preserves injectives. -/
theorem restrictLie_preservesInjectiveObjects :
    (restrictLieFunctor H.incl hinc hi).PreservesInjectiveObjects := by
  let _ := lieInduction_preservesMonomorphisms H P Q hP hi hinc hder
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (lieInductionAdjunction H P Q hP hi hinc hder)

end ClassicalFPP.RationalInduction
