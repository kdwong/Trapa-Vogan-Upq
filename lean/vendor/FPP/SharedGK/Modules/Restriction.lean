import SharedGK.Modules.Basic

/-! Restriction of joint actions on the given vector spaces. -/

noncomputable section
open CategoryTheory Langlands.RealCoveringGroups
namespace Langlands.HarishChandra.GK

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {K L g h : Type*} [Group K] [Group L]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : HarishChandraPair K g} {Q : HarishChandraPair L h}

/-- Restrict the two actions along homomorphisms of the group and Lie algebra. -/
def pullback (a : L →* K) (b : h →ₗ⁅ℂ⁆ g)
    (c : ∀ X : GK.{u} P, IsGKModule Q (X.compactAction.comp a) (X.lieAction.comp b)) :
    GK.{u} P ⥤ GK.{u} Q where
  obj X := ofActions (c X)
  map {X Y} f := (homEquiv (c X) (c Y)).symm
    (mkHom (linear f) (fun k ↦ group f (a k)) (fun Z ↦ lie f (b Z)))
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

instance (a : L →* K) (b : h →ₗ⁅ℂ⁆ g)
    (c : ∀ X : GK.{u} P, IsGKModule Q (X.compactAction.comp a) (X.lieAction.comp b)) :
    (pullback a b c).Additive where
  map_add := by intros; exact hom_ext rfl

/-- The isomorphism with prescribed underlying equivariant linear equivalence. -/
def isoOfLinearEquiv {X Y : GK.{u} P} (e : X.V ≃ₗ[ℂ] Y.V)
    (hk : ∀ k v, e (X.compactAction k v) = Y.compactAction k (e v))
    (hl : ∀ Z v, e (X.lieAction Z v) = Y.lieAction Z (e v)) : X ≅ Y :=
  (algebraic P).isoMk (Rep.mkIso (Representation.Equiv.mk e (by
    intro m
    change e.toLinearMap.comp (X.obj.ρ m) = (Y.obj.ρ m).comp e.toLinearMap
    rw [← X.joint_eq, ← Y.joint_eq]
    exact (mkHom e.toLinearMap hk hl).isIntertwining' m)))

end Langlands.HarishChandra.GK
