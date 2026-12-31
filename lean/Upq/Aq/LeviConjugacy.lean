import Upq.Aq.CompactConjugacy
import Upq.Aq.LeviCoefficient
import AlgebraicFPP.InductionStageTwist

/-! # Compact conjugacy and normalized inflation -/

noncomputable section
open ClassicalFPP CategoryTheory SectionFour RationalComodule
open scoped Classical
namespace Upq.Aq.Pf.Matching
open Representations WeylTensor
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ} {I J : Columns} {G : UnitaryPair p q}
  {P : Parabolic G I} {Q : Parabolic G J} (d : Matching P Q)
set_option backward.isDefEq.respectTransparency false

/-- Transfer the normalized inducing representation and remove the target determinant. -/
def transfer (X : Representations.{0} P.pair) : Representations.{0} Q.pair :=
  letI := finiteTangent Q.pair
  let h := pairCoordinate_adjoint_of_connected P.pair Q.pair d.compact d.levi
    Q.leviPresentation.separates Q.realized.connected P.leviPresentation.adjoint_differential
    Q.leviPresentation.adjoint_differential d.tangent
  untwist Q (pairCoordinateTransport P.pair Q.pair d.compact d.levi d.tangent h
    Q.leviPresentation.separates (normalizedType P X))

theorem normalized (X : Representations.{0} P.pair) (z : Q.levi) (v : X.V) :
    Q.normalized (d.transfer X) z v = P.normalized X (d.levi z) v := by
  unfold transfer
  rw [unshift]
  exact DFunLike.congr_fun (DFunLike.congr_fun (normalizedType_action P X) (d.levi z)) v

theorem inflated (X : Representations.{0} P.pair) (x : Q.N.parabolic) (v : X.V) :
    (Q.N.normalizedInflationFunctor.obj (d.transfer X)).action x v =
      (P.N.normalizedInflationFunctor.obj X).action (d.parabolic x) v := by
  refine (Q.normalized_project (d.transfer X) x v).symm.trans ?_
  exact (d.normalized X (Q.N.projection x) v).trans
    (by rw [← d.projection]; exact P.normalized_project X (d.parabolic x) v)

theorem diagonal (i) : d.levi (Q.diagonal (d.π i)) = P.diagonal i := by
  apply Subtype.ext
  apply G.coords.lie.toLinearEquiv.injective
  change G.coords.lie (d.change (Q.diagonal (d.π i)).val) = G.coords.lie (P.diagonal i).val
  rw [entries,Q.diagonal_matrix,P.diagonal_matrix]
  ext a b
  simp [Matrix.single_apply]

theorem character (X : Representations.{0} P.pair) (h : FiniteDimensional ℂ X.V) :
    WeylTensor.inducing Q d.π (d.transfer X) = WeylTensor.inducing P (Equiv.refl _) X := by
  have hf := inducing_weights Q d.π (d.transfer X) h
  have hg := inducing_weights P (Equiv.refl _) X h
  unfold Weights at hf hg
  have he : (fun i ↦ (Q.N.normalizedInflationFunctor.obj (d.transfer X)).action (coordinate Q d.π i)) =
      (fun i ↦ (P.N.normalizedInflationFunctor.obj X).action (coordinate P (Equiv.refl _) i)) := by
    funext i
    apply LinearMap.ext
    intro v
    rw [coordinate_unit,coordinate_unit]
    exact (d.normalized X (Q.diagonal (d.π i)) v).trans (by rw [d.diagonal]; rfl)
  rw [he] at hf
  exact moment_ext fun l ↦ (hf l).trans (hg l).symm

theorem restrict_intertwines {X : Representations.{0} P.N.ambientPair}
    {Y : Representations.{0} P.N.parabolicPair} (f : X.V →ₗ[ℂ] Y.V)
    (h : ∀ x : P.N.parabolic, ∀ v, f (X.action x.val v) = Y.action x (f v)) :
    IntertwinesRestriction P.N.parabolic.incl LinearMap.id X Y f := by
  apply (restrictLieFunctor_intertwines P.N.parabolic.incl P.N.parabolic_inclusion
    P.N.parabolic_adjoint X Y f).mp
  exact (show ConnectedPair P.N.parabolicPair from P.realized.connected).intertwines
    (Y := (P.restrictQ.obj X)) (Z := Y) f h

end Upq.Aq.Pf.Matching
end
