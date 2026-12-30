import ClassicalFPP.HeckeProjectives
import ClassicalFPP.PairHeckeEquivariant
import ClassicalFPP.PairKernels
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

noncomputable section

open CategoryTheory
open scoped DirectSum TensorProduct

namespace ClassicalFPP.PairHecke

universe u

variable {C ι g : Type u} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates C g} [P.Presentation]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "ℋ" => algebra D hD hfin P hP
local notation "K" => compactInclusion D hD hfin P hP
local notation "π" => action D hD hfin hP
local notation "e" => CompactHecke.localUnit D hD
local notation "j" => tensorQuotient D hD hfin P hP

private theorem recovered_projective {V : Type u} [AddCommGroup V] [Module ℂ V]
    (a : ℋ →ₙₐ[ℂ] Module.End ℂ V)
    (ha : ∀ (v : V), ∃ s : Finset ι, ∀ t : Finset ι, s ⊆ t → a (j (1 ⊗ₜ[ℂ] e t)) v = v)
    (lift : ∀ {Y Z : Representations.{u} P} (p : BalancedTensor.intertwiners (π Y) (π Z)),
      Function.Surjective p.1 → ∀ f : BalancedTensor.intertwiners a (π Z),
        ∃ g : BalancedTensor.intertwiners a (π Y), p.1.comp g.1 = f.1) :
    Projective (recoverGKModule D hD hfin P hP a ha) := by
  let T := recoverGKModule D hD hfin P hP a ha
  have hT : π T = a := recoverGKModule_action D hD hfin hP a ha
  constructor
  intro Y Z f p _
  let q : BalancedTensor.intertwiners (π Y) (π Z) := ⟨Representations.linearMap p,
    action_intertwines D hD hfin hP Y _ (Representations.morphism_intertwines p)⟩
  let k : BalancedTensor.intertwiners a (π Z) :=
    ⟨Representations.linearMap f, fun x v ↦
      (congrArg (fun b ↦ Representations.linearMap f (b x v)) hT).symm.trans
        (action_intertwines D hD hfin hP T _ (Representations.morphism_intertwines f) x v)⟩
  obtain ⟨g, hg⟩ := lift q (Representations.surjective_of_epi p) k
  let m : T ⟶ Y := Representations.ofMap g.1
    ((action_intertwines_iff D hD hfin hP (X := T) (Y := Y) g.1).mp
      (fun x v ↦ (congrArg (fun b ↦ g.1 (b x v)) hT).trans (g.2 x v)))
  exact ⟨m, Representations.hom_ext hg⟩


private def localIndex (X : Representations.{u} P) (x : X.V) : Finset ι :=
  Classical.choose (exists_localUnit_pairAction D hD hfin hP X x)

private def fixingIdempotent (X : Representations.{u} P) (x : X.V) : ℋ :=
  K (e (localIndex D hD hfin hP X x))

private theorem fixingIdempotent_mul (X : Representations.{u} P) (x : X.V) :
    fixingIdempotent D hD hfin hP X x * fixingIdempotent D hD hfin hP X x =
      fixingIdempotent D hD hfin hP X x :=
  (map_mul K _ _).symm.trans (congrArg K (CompactHecke.localUnit_idempotent D hD _))

private theorem fixingIdempotent_fixes (X : Representations.{u} P) (x : X.V) :
    π X (fixingIdempotent D hD hfin hP X x) x = x := by
  let s := localIndex D hD hfin hP X x
  have h := Classical.choose_spec (exists_localUnit_pairAction D hD hfin hP X x)
  exact h s Finset.Subset.rfl


attribute [local irreducible] localIndex fixingIdempotent action tensorQuotient compactInclusion HeckeProjectives.sumAction

set_option maxHeartbeats 380000 in
include D hD hfin hP in
/-- The category of algebraic joint modules has enough projectives under the coalgebra decomposition hypotheses. -/
theorem enoughProjectives : EnoughProjectives (Representations.{u} P) := by
  classical
  constructor
  intro X
  let E : X.V → ℋ := fixingIdempotent D hD hfin hP X
  have hE := fixingIdempotent_mul D hD hfin hP X
  have hx := fixingIdempotent_fixes D hD hfin hP X
  let W : Type u := ⨁ x, ↥(HeckeProjectives.principal (E x))
  let A : ℋ →ₙₐ[ℂ] Module.End ℂ W := HeckeProjectives.sumAction E
  let units : Finset ι → ℋ := fun t ↦ j (1 ⊗ₜ[ℂ] e t)
  have hu' (k : ℋ) : ∃ s, ∀ t, s ⊆ t → units t * k = k := by
    simpa only [units, tensorQuotient, LinearMap.coe_mk, AddHom.coe_mk] using
      exists_left_localUnit D hD hfin P hP k
  let hu := HeckeProjectives.sum_localUnit E units hu'
  let Q := recoverGKModule (V := W) D hD hfin P hP A hu
  have hQ : π Q = A := recoverGKModule_action (V := W) D hD hfin hP A hu
  obtain ⟨f, hf⟩ := HeckeProjectives.exists_principal_cover (π X) E hE hx
  let p : Q ⟶ X := Representations.ofMap f.1 ((action_intertwines_iff D hD hfin hP (X := Q) (Y := X) f.1).mp
    (fun k v ↦ (congrArg (fun b ↦ f.1 (b k v)) hQ).trans (f.2 k v)))
  have hproj : Projective Q := recovered_projective (V := W) D hD hfin hP A hu
    (fun {Y Z} p hp f ↦ HeckeProjectives.sum_lift (π Y) (π Z) E hE p hp f)
  exact ⟨{ p := Q, f := p, projective := hproj, epi := Representations.epi_of_surjective p hf }⟩

end ClassicalFPP.PairHecke
