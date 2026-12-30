import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Serre
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairActions

/-! The group and Lie algebra operators of the shared abelian category. -/

noncomputable section

open CategoryTheory Langlands.RealCoveringGroups
namespace Langlands.HarishChandra.GK

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} (X : GK.{u} P)

abbrev V : ModuleCat.{u} ℂ := (underlying P).obj X

theorem generator_relations (x : X.V) : Relations P X.obj.ρ x :=
  (exists_joint_iff P _).mp X.property x

/-- The given compact action of the ABPTV object. -/
abbrev compactAction : Representation ℂ K X.V := X.compact

/-- The given Lie action of the ABPTV object. -/
abbrev lieAction : g →ₗ⁅ℂ⁆ Module.End ℂ X.V := X.differential

theorem isGK : IsGKModule P X.compactAction X.lieAction := X.compatible

abbrev toJointRepresentation : JointRepresentation.{u} K g :=
  ⟨X.V, X.compactAction, X.lieAction⟩

theorem isHC_iff : harishChandra P X ↔ IsHarishChandraModule P X.compactAction X.lieAction := by
  refine ⟨?_, fun h ↦ ⟨_, _, h, X.joint_eq.symm⟩⟩
  rintro ⟨ρ, σ, h, e⟩
  have a : X.compactAction = ρ := MonoidHom.ext fun k ↦ DFunLike.congr_fun e (FreeMonoid.of (Sum.inl (β := g) k))
  have b : X.lieAction = σ := LieHom.ext fun Y ↦ DFunLike.congr_fun e (FreeMonoid.of (Sum.inr (α := K) Y))
  rwa [a, b]

variable {X} {Y : GK.{u} P}

abbrev linear (f : X ⟶ Y) : X.V →ₗ[ℂ] Y.V := f.hom.hom.toLinearMap

theorem group (f : X ⟶ Y) (k : K) (x : X.V) :
    linear f (X.compactAction k x) = Y.compactAction k (linear f x) :=
  (Hom.group (intertwiner f X.joint_eq.symm Y.joint_eq.symm)).isIntertwining _ _ k x

theorem lie (f : X ⟶ Y) (Z : g) (x : X.V) :
    linear f (X.lieAction Z x) = Y.lieAction Z (linear f x) :=
  Hom.lie (intertwiner f X.joint_eq.symm Y.joint_eq.symm) Z x

/-- Form the shared morphism with the given underlying linear map. -/
def ofLinear (f : X.V →ₗ[ℂ] Y.V)
    (hk : ∀ k x, f (X.compactAction k x) = Y.compactAction k (f x))
    (hl : ∀ Z x, f (X.lieAction Z x) = Y.lieAction Z (f x)) : X ⟶ Y :=
  ObjectProperty.homMk (Rep.ofHom ⟨f, fun m ↦ by
    rw [← X.joint_eq, ← Y.joint_eq]
    exact (mkHom f hk hl).isIntertwining' m⟩)

theorem hom_ext {f f' : X ⟶ Y} (h : linear f = linear f') : f = f' :=
  (underlying P).map_injective (ModuleCat.hom_ext h)

theorem nonempty_iso_iff (X Y : GK.{u} P) :
    Nonempty (X ≅ Y) ↔ X.toJointRepresentation.IsIsomorphic Y.toJointRepresentation := by
  constructor
  · rintro ⟨e⟩
    exact ⟨((underlying P).mapIso e).toLinearEquiv, group e.hom, lie e.hom⟩
  rintro ⟨i, hk, hl⟩
  refine ⟨(algebraic P).isoMk (Rep.mkIso (Representation.Equiv.mk i ?_))⟩
  intro m
  change i.toLinearMap.comp (X.obj.ρ m) = (Y.obj.ρ m).comp i.toLinearMap
  rw [← X.joint_eq, ← Y.joint_eq]
  exact (mkHom i.toLinearMap hk hl).isIntertwining' m

end Langlands.HarishChandra.GK
