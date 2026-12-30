import ClassicalFPP.PairDualCompletionRestriction

noncomputable section

open CategoryTheory WithConv ClassicalFPP.RationalComodule ClassicalFPP.Representations ClassicalFPP.CompactHecke
open scoped TensorProduct

namespace ClassicalFPP.PairHecke

universe u

variable {B g ι : Type u} [CommRing B] [HopfAlgebra ℂ B] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hB : AlgebraicPointsSeparate B)

set_option maxHeartbeats 1650000 in
set_option backward.isDefEq.respectTransparency false in
include hDfin in
/-- A pair morphism into the rational contragredient is surjective if its
pairing separates the original coefficient and the transposed compact local
identities have finite-dimensional images. -/
theorem surjective_restrictedDual_of_separating_finiteSupport
    {X Y : Representations.{u} P} (f : X ⟶ restrictedDualModule Y hB hP)
    (hsep : ∀ v : Y.V, (∀ x : X.V, restrictedDualEvaluation Y.coaction hB (linearMap f x) v = 0) → v = 0)
    (hfin : ∀ s : Finset ι, FiniteDimensional ℂ (LinearMap.range (CompactHecke.inverseCut D hD Y.coaction s))) :
    Function.Surjective (linearMap f) := by
  let T := restrictedDualModule Y hB hP
  let ev := restrictedDualEvaluation Y.coaction hB
  intro φ
  obtain ⟨s, hs⟩ := exists_localUnit_pairAction D hD hDfin hP T φ
  let a := CompactHecke.localUnit D hD s
  let b := compactInclusion D hD hDfin P hP a
  let A := CompactHecke.inverseCut D hD Y.coaction s
  let V := LinearMap.range A
  let _ : FiniteDimensional ℂ V := hfin s
  let β : X.V →ₗ[ℂ] Module.Dual ℂ V := V.subtype.dualMap.comp (ev.comp (linearMap f))
  have hβ : Function.Injective β.flip := by
    intro v w e
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hsep
    intro x
    have hx : ev (linearMap f x) v.val = ev (linearMap f x) w.val :=
      LinearMap.congr_fun e x
    change ev (linearMap f x) (v.val - w.val) = 0
    rw [map_sub, hx, sub_self]
  obtain ⟨x, hx⟩ := (LinearMap.flip_injective_iff₂.mp hβ) (V.subtype.dualMap (ev φ))
  have he (t : T.V) (v : Y.V) : ev (action D hD hDfin hP T b t) v = ev t (A v) := by
    have h := pairAction_compact_apply D hD hDfin hP T a t
    have hT : T.coaction = restrictedDualCoaction Y.coaction hB :=
      (inferInstance : P.Presentation).action_injective (Representations.action_coaction T)
    unfold Representations.coact at h
    rw [hT] at h
    exact (congrArg (fun u : T.V ↦ ev u v) h).trans
      (LinearMap.congr_fun (restrictedDual_fullDualAction Y.coaction hB
        (a : WithConv (B →ₗ[ℂ] ℂ)) t) v)
  have hφ : action D hD hDfin hP T b φ = φ := hs s Finset.Subset.rfl
  refine ⟨action D hD hDfin hP X b x, restrictedDualEvaluation_injective Y.coaction hB ?_⟩
  apply LinearMap.ext
  intro v
  have h := (action_intertwines_iff D hD hDfin hP (linearMap f)).2
    (morphism_intertwines f) b x
  let y : V := ⟨A v, LinearMap.mem_range_self A v⟩
  have hy : ev (linearMap f x) (A v) = ev φ (A v) := LinearMap.congr_fun hx y
  exact (congrArg (fun t : T.V ↦ ev t v) h).trans
    ((he (linearMap f x) v).trans (hy.trans
      ((he φ v).symm.trans (congrArg (fun t : T.V ↦ ev t v) hφ))))

end ClassicalFPP.PairHecke
