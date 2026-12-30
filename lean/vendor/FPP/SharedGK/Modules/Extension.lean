import SharedGK.Modules.Basic
import SharedGK.Modules.Structure
import ClassicalFPP.RationalPoints

/-! # Enlarging the Lie algebra with the same algebraic group -/

noncomputable section

open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.GKCoordinates.Presentation

variable {A g h : Type*} [CommRing A] [HopfAlgebra ℂ A]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates A g} (R : P.Presentation) (Q : GKCoordinates A h)
  (i : g →ₗ⁅ℂ⁆ h) (hi : i.comp P.inclusion = Q.inclusion)
  (hc : (i.toLinearMap.rTensor A).comp P.adjoint.coact = Q.adjoint.coact.comp i.toLinearMap)

include hi hc in
theorem conjugation (k : R.K) (Y : R.pair.group.Lie) :
    ∃ Z, R.pair.group.IsConjugateTangent k Y Z ∧
      Q.inclusion (R.tangent Z) = R.action Q.adjoint k (Q.inclusion (R.tangent Y)) := by
  obtain ⟨Z, hZ, he⟩ := R.pair.equivariant k Y
  refine ⟨Z, hZ, ?_⟩
  rw [← hi, LieHom.comp_apply, LieHom.comp_apply, R.embedding, he,
    ← R.adjoint_action, R.action_apply, R.action_apply, ← R.embedding]
  exact (atPoint_natural (R.point k) i.toLinearMap hc (P.inclusion (R.tangent Y))).symm

/-- The given compact algebraic group acts on a larger Lie algebra.
All infinitesimal equations are tested using the original coordinate ring. -/
def extendLie [FiniteDimensional ℂ h] (inj : Function.Injective Q.inclusion)
    (hb : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (hd : letI := Q.adjoint
      ∀ (D : AlgebraicGroupLieAlgebra ℂ A) (x : h),
        TauCeti.Comodule.coactComponent (tangentFunctional A D) x = ⁅Q.inclusion D, x⁆)
    (j : g →ₗ⁅ℂ⁆ h) (hj : j.comp P.inclusion = Q.inclusion)
    (ha : (j.toLinearMap.rTensor A).comp P.adjoint.coact = Q.adjoint.coact.comp j.toLinearMap) :
    Q.Presentation := by
  let _ := Q.adjoint
  let H : HarishChandraPair R.K h :=
    { group := R.pair.group
      reductive := R.pair.reductive
      finite := inferInstance
      embedding := j.comp R.pair.embedding
      injective := by
        intro Y Z he
        apply R.pair.injective
        rw [← R.embedding, ← R.embedding]
        apply congrArg P.inclusion
        apply inj
        rw [← hj, LieHom.comp_apply, LieHom.comp_apply, R.embedding, R.embedding]
        exact he
      adjoint := R.action Q.adjoint
      rational := ABPTV.rational _ _
      map_lie := by
        intro k x y
        rw [R.action_apply, R.action_apply, R.action_apply]
        exact atPoint_lie (R.point k) Q.adjoint hb x y
      equivariant := by
        intro k Y
        obtain ⟨Z, hZ, he⟩ := R.conjugation Q j hj ha k Y
        rw [← hj, LieHom.comp_apply, LieHom.comp_apply, R.embedding, R.embedding] at he
        exact ⟨Z, hZ, he⟩
      differential := by
        intro Y
        have e : LieAlgebra.ad ℂ h (j (R.pair.embedding Y)) =
            (ABPTV.asComodule (R.coaction Q.adjoint)).contraction (R.pair.group.tangent Y) := by
          rw [R.contraction, ← R.embedding, show j (P.inclusion (R.tangent Y)) = Q.inclusion (R.tangent Y) from DFunLike.congr_fun hj _]
          exact LinearMap.ext fun x ↦ (hd (R.tangent Y) x).symm
        change R.pair.group.HasDifferential _ _ (LieAlgebra.ad ℂ h (j (R.pair.embedding Y)))
        rw [e]
        exact R.pair.group.hasDifferential_of_coaction (ABPTV.asComodule (R.coaction Q.adjoint))
          (fun _ ↦ rfl) Y }
  exact
    { K := R.K
      pair := H
      coord := R.coord
      tangent := R.tangent
      onto := R.onto
      differential := R.differential
      embedding := by
        intro Y
        rw [← hj, LieHom.comp_apply, R.embedding]
        rfl
      adjoint := fun k ↦ LinearMap.ext fun x ↦ (R.action_apply Q.adjoint k x).symm }

end ClassicalFPP.GKCoordinates.Presentation
