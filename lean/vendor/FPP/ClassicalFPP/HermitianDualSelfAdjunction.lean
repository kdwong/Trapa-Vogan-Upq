import ClassicalFPP.PairHermitianDualExact
import ClassicalFPP.PairHermitianTranspose

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open scoped ComplexConjugate

namespace ClassicalFPP.Representations

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "D" => restrictedHermitianDualFunctor γ hB hP
local notation "ev" => fun X ↦ restrictedHermitianEvaluation X γ hB hP
local notation "tr" => restrictedHermitianTranspose γ hB hP

theorem restrictedHermitianTranspose_precompose {X X' Y : Representations.{u} P}
    (i : X' ⟶ X) (f : X ⟶ (D).obj (Opposite.op Y)) :
    tr (i ≫ f) = tr f ≫ (D).map i.op := by
  apply hom_ext
  apply LinearMap.ext
  intro y
  apply restrictedHermitianEvaluation_injective X' γ hB hP
  apply LinearMap.ext
  intro x
  change ev X' (linearMap (tr (i ≫ f)) y) x =
    ev X' (linearMap ((D).map i.op) (linearMap (tr f) y)) x
  calc
    _ = conj (ev Y (linearMap (i ≫ f) x) y) :=
      restrictedHermitianTranspose_evaluation γ hB hP _ y x
    _ = conj (ev Y (linearMap f (linearMap i x)) y) := rfl
    _ = ev X (linearMap (tr f) y) (linearMap i x) :=
      (restrictedHermitianTranspose_evaluation γ hB hP _ y _).symm
    _ = _ := (restrictedHermitianDualFunctor_evaluation γ hB hP i (linearMap (tr f) y) x).symm

set_option maxHeartbeats 650000 in
/-- Hermitian transposition gives the natural adjunction between the two
opposite-category versions of rational Hermitian duality. -/
def restrictedHermitianDualAdjunction : (D).rightOp ⊣ D :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := fun f ↦ tr f.unop
          invFun := fun f ↦ (tr f).op
          left_inv := fun f ↦ congrArg Quiver.Hom.op
            (restrictedHermitianTranspose_involutive γ hB hP f.unop)
          right_inv := fun f ↦ restrictedHermitianTranspose_involutive γ hB hP f }
      homEquiv_naturality_left_symm := by
        intro X' X Y i f
        exact congrArg Quiver.Hom.op (restrictedHermitianTranspose_precompose γ hB hP i f)
      homEquiv_naturality_right := by
        intro X Y Y' f i
        exact restrictedHermitianTranspose_precompose γ hB hP i.unop f.unop }

theorem restrictedHermitianDualAdjunction_homEquiv_symm_unop
    (X Y : Representations.{u} P) (f : X ⟶ (D).obj (Opposite.op Y)) :
    (((restrictedHermitianDualAdjunction γ hB hP).homEquiv X (Opposite.op Y)).symm f).unop =
      tr f := by
  unfold restrictedHermitianDualAdjunction
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  rfl

end ClassicalFPP.Representations
