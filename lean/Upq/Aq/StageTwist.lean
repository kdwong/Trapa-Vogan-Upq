import Upq.Aq.StageFactors
import ClassicalFPP.SectionFourRestrictedPairCharacter
import SharedGK.CharacterTwists.DerivedTwist

/-! # A single twist for the outer characters and normalization -/
noncomputable section
open ClassicalFPP ClassicalFPP.SectionFour CategoryTheory
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
open ClassicalFPP.SectionSix
namespace Upq.Aq.Nest
attribute [local instance 100] LieRing.ofAssociativeRing
open UnitaryMatrixCoordinates ABPTV
variable {p q r s : ℕ} {A B I : Columns} {G : UnitaryPair p q} {H : UnitaryPair r s}
  {P : Parabolic H A} {Q : Parabolic H B} {R : Parabolic G I}
  {k : Fin B.length} {u : Within Q.layout k p q}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Outer
variable (Q : Parabolic H B)

def blockProjection : Q.N.parabolic →ₗ⁅ℂ⁆ Q.layout.diag H :=
  restrictImage (Q.levi.incl.comp Q.N.projection) _ fun x ↦
    (Q.levi_entries _).mp (Q.N.projection x).property

theorem projectionPair : PairLieInclusion Q.N.parabolicPair Q.realized.levi (blockProjection Q) := by
  have he : (blockProjection Q).comp Q.N.parabolicPair.inclusion = Q.realized.levi.inclusion := by
    apply LieHom.ext
    intro D
    apply Subtype.ext
    exact (congrArg Q.levi.incl (DFunLike.congr_fun Q.N.projection_inclusion D)).trans
      (Q.tangent_inclusion D)
  let := finiteTangent Q.N.parabolicPair
  exact ⟨he,GKCoordinates.inclusion_adjoint _ _ Q.realized.connected _ he⟩

def inducing : PairCharacter Q.N.parabolicPair :=
  restrictPairCharacterLie Q.realized.char (blockProjection Q) (projectionPair Q)

def twist : PairCharacter Q.N.parabolicPair :=
  finitePairCharacterProduct Finset.univ (fun b : Bool ↦ if b then Q.N.determinant else inducing Q)

theorem inducing_diff (x : Q.N.parabolic) :
    (inducing Q).differential x = Q.layout.traces (H.coords.lie x.val) := by
  change Q.realized.char.differential (blockProjection Q x) = _
  rw [Q.realized.char_differential]
  unfold Layout.traces
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (_ * ·) ?_
  exact (Q.projection_entries x i i).trans (if_pos rfl)

theorem twist_diff (x : Q.N.parabolic) :
    (twist Q).differential x = Q.layout.traces (H.coords.lie x.val) + Q.N.determinant.differential x := by
  rw [twist,DetPower.product_differential,Fintype.sum_bool]
  simp only [if_true,Bool.false_eq_true,if_false,inducing_diff,add_comm]

def normalized (k : Fin B.length) : PairCharacter (Within.stagePair Q k) :=
  restrictPairCharacterLie (twist Q) _ (Within.stable Q k).inclusion

end Outer

namespace Compatible
open Outer Within
variable (h : Compatible P Q R u)

def fineTwist : PairCharacter h.outerPair :=
  restrictPairCharacterCompact (twist Q) h.outerMap (compactPullback_restrict _ _)

def middleTwist : PairCharacter h.fine :=
  restrictPairCharacterCompact (normalized Q k) h.outerMap (compactPullback_restrict _ _)

def projectPair : PairMap h.outerPair R.N.ambientPair where
  coordinate := h.innerMap
  lie := u.extract G
  compatibility := h.projection_diff

def intermediate (Y : Representations.{0} R.N.ambientPair) : Representations.{0} h.outerPair :=
  pairCharacterTwist h.fineTwist ((h.projectPair.restrict P.realized.connected).obj Y)

theorem intermediate_action (Y : Representations.{0} R.N.ambientPair) (x : Q.N.parabolic) (v : Y.V) :
    (h.intermediate Y).action x v = Y.action (u.extract G x) v + (twist Q).differential x • v :=
  pairCharacterTwist_action _ _ _ _

theorem intermediate_rest (Y : Representations.{0} R.N.ambientPair) (x : Q.N.parabolic)
    (hx : u.extract G x = 0) (v : Y.V) :
    (h.intermediate Y).action x v = (twist Q).differential x • v := by
  rw [h.intermediate_action,hx,map_zero,LinearMap.zero_apply,zero_add]

end Compatible

theorem normalized_action {Z : Representations.{0} Q.pair} (x : Q.N.parabolic) (v : Z.V) :
    (Q.N.normalizedInflationFunctor.obj Z).action x v =
      Z.action (Q.N.projection x) v + Q.N.determinant.differential x • v :=
  pairCharacterTwist_action _ _ _ _

end Upq.Aq.Nest
end
