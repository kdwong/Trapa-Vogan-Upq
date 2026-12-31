import Upq.Aq.RadicalAction
import SharedGK.CharacterTwists.InverseCharacter

/-! # Descent of the nilradical quotient to the Levi -/

noncomputable section
open ClassicalFPP CategoryTheory
open ClassicalFPP.Representations
open scoped Classical TensorProduct
namespace Upq.Aq.Parabolic
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} (P : Parabolic G I)

theorem into_inclusion : P.into.comp P.pair.inclusion = P.N.parabolicPair.inclusion := by
  apply LieHom.ext
  intro D
  apply Subtype.ext
  exact DFunLike.congr_fun (P.levi_inclusion.trans P.N.parabolic_inclusion.symm) D

theorem into_adjoint : (P.into.toLinearMap.rTensor P.B).comp P.pair.adjoint.coact =
    P.N.parabolicPair.adjoint.coact.comp P.into.toLinearMap := by
  apply LinearMap.ext
  intro x
  apply Module.Flat.rTensor_preserves_injective_linearMap
    P.N.parabolic.incl.toLinearMap (fun _ _ ↦ Subtype.ext)
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← LinearMap.rTensor_comp_apply]
  exact (LinearMap.congr_fun P.levi_adjoint x).trans
    (LinearMap.congr_fun P.N.parabolic_adjoint (P.into x)).symm

variable (X : Representations.{0} P.N.parabolicPair)

/-- On the nilradical quotient, the normalization of induction is undone
by the inverse determinant character before restriction to the Levi. -/
abbrev unnormalize (Y : Representations.{0} P.N.parabolicPair) : Representations.{0} P.pair :=
  (restrictLieFunctor P.into P.into_inclusion P.into_adjoint).obj
    (pairCharacterTwist (inversePairCharacter P.N.determinant) Y)

theorem unnormalize_action (Y : Representations.{0} P.N.parabolicPair)
    (x : P.N.parabolic) (w : Y.V) :
    (P.N.normalizedInflationFunctor.obj (P.unnormalize Y)).action x w =
      Y.action (P.into (P.N.projection x)) w := by
  let u := P.into (P.N.projection x)
  refine (P.normalized_project (P.unnormalize Y) x w).symm.trans ?_
  refine (P.normalized_apply (P.unnormalize Y) (P.N.projection x) w).trans ?_
  have ht := pairCharacterTwist_action (inversePairCharacter P.N.determinant) Y u w
  refine (congrArg (· + P.N.determinant.differential u • w) ht).trans ?_
  rw [inversePairCharacter_differential,neg_smul,add_assoc,neg_add_cancel,add_zero]

abbrev leviQuotient := P.unnormalize (P.radicalPart X).quotientGK

theorem quotient_action (x : P.N.parabolic) (w : (P.radicalPart X).quotientGK.V) :
    (P.N.normalizedInflationFunctor.obj (P.leviQuotient X)).action x w =
      (P.radicalPart X).quotientGK.action x w := by
  let Y := (P.radicalPart X).quotientGK
  have hn : Y.action (x - P.into (P.N.projection x)) = 0 := by
    obtain ⟨u,hu⟩ := (P.nilInclusion_range (x - P.into (P.N.projection x))).mp (by
      rw [map_sub,P.project_into,sub_self])
    rw [← hu]
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := (P.nilSpan X).mkQ_surjective z
    have h := (P.radicalPart X).projection_intertwines.1 (P.nilInclusion u) v
    exact h.symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr (P.nil_mem X u v))
  rw [map_sub,sub_eq_zero] at hn
  exact (P.unnormalize_action Y x w).trans (DFunLike.congr_fun hn.symm w)

def leviProjection : X ⟶ P.N.normalizedInflationFunctor.obj (P.leviQuotient X) :=
  ofMap (X := X) (Y := P.N.normalizedInflationFunctor.obj (P.leviQuotient X)) (P.radicalPart X).projection
    ((show ConnectedPair P.N.parabolicPair from P.realized.connected).intertwines _
      (fun x v ↦ ((P.radicalPart X).projection_intertwines.1 x v).trans
        (P.quotient_action X x _).symm))

theorem leviProjection_surjective : Function.Surjective (linearMap (P.leviProjection X)) :=
  (P.nilSpan X).mkQ_surjective

theorem leviProjection_kernel : (linearMap (P.leviProjection X)).ker = P.nilSpan X :=
  Submodule.ker_mkQ _

end Upq.Aq.Parabolic
end
