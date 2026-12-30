import SharedGK.Modules.Basic
import SharedGK.Modules.Restriction
import SharedGK.Modules.CoactionMaps
import SharedGK.CharacterTwists.CharacterData

/-! Twists of algebraic modules by a group character and its differential. -/

noncomputable section
open CategoryTheory ClassicalFPP ClassicalFPP.ABPTV Langlands.RealCoveringGroups

open scoped TensorProduct

namespace Langlands.HarishChandra.GK

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} (χ : PairCharacter (standard H))

/-- Tensoring with the one-dimensional character leaves the space fixed. -/
abbrev twisted (X : GK.{u} H) : GK.{u} H :=
  ofCoaction (H := H) (letI := X.coaction; RationalComodule.twist χ.value)
    (characterTwistAt X.V X.lieAction χ.differential 1)
    (GKCoordinates.twist_equations X.lieAction X.coaction X.coaction_equations
      χ.value _ χ.differential.toLinearMap
      (fun x v ↦ by
        change characterTwistAt X.V X.lieAction χ.differential 1 x v =
          X.lieAction x v + χ.differential x • v
        simpa only [one_mul] using characterTwistAt_apply X.lieAction χ.differential 1 x v)
      χ.adjoint χ.tangent)

theorem twisted_lieAction (X : GK.{u} H) (Z : g) (v : X.V) :
    (twisted χ X).lieAction Z v = X.lieAction Z v + χ.differential Z • v := by
  change characterTwistAt X.V X.lieAction χ.differential 1 Z v = _
  simpa only [one_mul] using characterTwistAt_apply X.lieAction χ.differential 1 Z v

theorem twisted_compactAction (X : GK.{u} H) (k : K) (v : X.V) :
    (twisted χ X).compactAction k v = H.group.point k χ.value.val • X.compactAction k v := by
  refine Eq.trans ?_ (congrArg (H.group.point k χ.value.val • ·)
    (LinearMap.congr_fun (DFunLike.congr_fun X.coaction_action k) v))
  let p := H.group.point k
  change LinearMap.tensorComponent p.toLinearMap
    (RationalComodule.shift X.V χ.value.val (X.coact v)) =
      p χ.value.val • LinearMap.tensorComponent p.toLinearMap (X.coact v)
  generalize X.coact v = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw, smul_add]
  | tmul v b => simp [RationalComodule.shift, LinearMap.lTensor_tmul, smul_smul]

/-- Twisting retains the underlying linear map of each morphism. -/
def twist (χ : PairCharacter (standard H)) : GK.{u} H ⥤ GK.{u} H where
  obj := twisted χ
  map {X Y} f := ofLinear (X := twisted χ X) (Y := twisted χ Y) (linear (X := X) (Y := Y) f)
    (by
      intro k v
      change X.V at v
      refine (congrArg (linear f) (twisted_compactAction χ X k v)).trans ?_
      rw [map_smul]
      exact (congrArg (H.group.point k χ.value.val • ·) (group f k v)).trans
        (twisted_compactAction χ Y k (linear f v)).symm)
    (by
      intro Z v
      change X.V at v
      refine (congrArg (linear f) (twisted_lieAction χ X Z v)).trans ?_
      rw [map_add, map_smul]
      exact (congrArg (· + χ.differential Z • linear f v) (lie f Z v)).trans
        (twisted_lieAction χ Y Z (linear f v)).symm)
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

instance : (twist.{u} χ).Additive where
  map_add := by intros; exact hom_ext rfl

end Langlands.HarishChandra.GK
