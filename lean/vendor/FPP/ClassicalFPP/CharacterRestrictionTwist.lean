import ClassicalFPP.CharacterTwistInterchange
import SharedGK.Modules.Basic
import ClassicalFPP.PairCharacterPullbackSum
import ClassicalFPP.LieRestrictionInduction

noncomputable section
open CategoryTheory ClassicalFPP.SectionFour ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 405000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.PairCharacter

universe u
variable {B g l : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates B g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]

private theorem shift_commutes (V : Type u) [AddCommGroup V] [Module ℂ V]
    (x y : B) (z : V ⊗[ℂ] B) : shift V x (shift V y z) = shift V y (shift V x z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul w b =>
    change w ⊗ₜ[ℂ] ((b * y) * x) = w ⊗ₜ[ℂ] ((b * x) * y)
    rw [mul_right_comm]

private theorem shift_restriction (W : Type u) [AddCommGroup W] [Module ℂ W]
    (x y : B) (f a b c d e h : W →ₗ[ℂ] W ⊗[ℂ] B)
    (ha : a = f) (hb : b = (shift W x).comp a) (hc : c = (shift W y).comp b)
    (hd : d = (shift W y).comp f) (he : e = d) (hh : h = (shift W x).comp e) :
    h.comp LinearMap.id =
      (TensorProduct.map (LinearMap.id : W →ₗ[ℂ] W) (LinearMap.id : B →ₗ[ℂ] B)).comp c := by
  rw [TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id, hh, he, hd, hc, hb, ha]
  exact LinearMap.ext (fun v ↦ shift_commutes W x y (f v))

/-- Twisting by a pulled back character interchanges with an
arbitrary character twist after restriction along a Lie homomorphism. -/
def restrictionTwistIso (p : g →ₗ⁅ℂ⁆ l) (hi : p.comp P.inclusion = L.inclusion)
    (ha : (p.toLinearMap.rTensor B).comp P.adjoint.coact =
      L.adjoint.coact.comp p.toLinearMap)
    (δ : PairCharacter P) (χ : PairCharacter L) (Z : Representations.{u} L) :
    pairCharacterTwist (χ.pullbackAlong p hi ha)
        (pairCharacterTwist δ ((Representations.restrictLieFunctor p hi ha).obj Z)) ≅
      pairCharacterTwist δ ((Representations.restrictLieFunctor p hi ha).obj (pairCharacterTwist χ Z)) := by
  let ψ := χ.pullbackAlong p hi ha
  let R := Representations.restrictLieFunctor p hi ha
  let U := pairCharacterTwist ψ (pairCharacterTwist δ (R.obj Z))
  let V := pairCharacterTwist δ (R.obj (pairCharacterTwist χ Z))
  refine Representations.isoOfLinearEquiv (X := U) (Y := V) (LinearEquiv.refl ℂ Z.V) ⟨?_, ?_⟩
  · intro x v
    exact characterTwistAt_interchange p δ.differential χ.differential Z.action x v
  · exact shift_restriction Z.V (δ.value : B) (χ.value : B) Z.coact
      (R.obj Z).coact (pairCharacterTwist δ (R.obj Z)).coact U.coact
      (pairCharacterTwist χ Z).coact (R.obj (pairCharacterTwist χ Z)).coact V.coact
      (Representations.restrictLieFunctor_coact p hi ha Z)
      (pairCharacterTwist_coact δ (R.obj Z))
      (pairCharacterTwist_coact ψ (pairCharacterTwist δ (R.obj Z)))
      (pairCharacterTwist_coact χ Z)
      (Representations.restrictLieFunctor_coact p hi ha (pairCharacterTwist χ Z))
      (pairCharacterTwist_coact δ (R.obj (pairCharacterTwist χ Z)))

end ClassicalFPP.PairCharacter
