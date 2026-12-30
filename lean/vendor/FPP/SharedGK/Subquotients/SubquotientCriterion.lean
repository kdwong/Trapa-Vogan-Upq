import SharedGK.Modules.Basic
import SharedGK.Subquotients.Constituents
import SharedGK.Modules.Restriction
import Mathlib.CategoryTheory.Preadditive.Schur

/-! Subquotients and simple objects for the two simultaneous actions. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.GK

universe u
variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] {P : HarishChandraPair K g}
  {X Y : GK.{u} P}

theorem mono_of_injective (f : X ⟶ Y) (h : Function.Injective (linear f)) : Mono f :=
  (underlying P).mono_of_mono_map ((ModuleCat.mono_iff_injective _).mpr h)

theorem epi_of_surjective (f : X ⟶ Y) (h : Function.Surjective (linear f)) : Epi f :=
  (underlying P).epi_of_epi_map ((ModuleCat.epi_iff_surjective _).mpr h)

/-- An algebraic subquotient is the target of an epimorphism from a subobject. -/
def IsSubquotient (X Y : GK.{u} P) : Prop :=
  ∃ (S : GK.{u} P) (i : S ⟶ Y) (q : S ⟶ X), Mono i ∧ Epi q

theorem isSubquotient_iff (X Y : GK.{u} P) :
    X.IsSubquotient Y ↔
      X.toJointRepresentation.IsJointSubquotient Y.toJointRepresentation P := by
  constructor
  · rintro ⟨S, i, q, hi, hq⟩
    exact ⟨X.isGK, Y.isGK, S.toJointRepresentation, S.isGK, linear i, linear q,
      ⟨group i, lie i⟩, ⟨group q, lie q⟩, injective i, surjective q⟩
  rintro ⟨_, _, S, hS, i, q, hi, hq, hinj, hsurj⟩
  let j : ofActions hS ⟶ Y := ofLinear i hi.1 hi.2
  let p : ofActions hS ⟶ X := ofLinear q hq.1 hq.2
  exact ⟨_, j, p, mono_of_injective j hinj, epi_of_surjective p hsurj⟩

/-- Categorical simplicity is irreducibility for the algebra generated
by the entire group and the Lie algebra. -/
theorem simple_iff (X : GK.{u} P) :
    Simple X ↔ X.toJointRepresentation.JointlyIrreducible := by
  constructor
  · intro h
    have hn : Nontrivial X.V := by
      by_contra! ht
      exact id_nonzero X (hom_ext (LinearMap.ext fun v ↦ Subsingleton.elim _ _))
    apply (isSimpleModule_jointActionModule_iff X.compactAction X.lieAction).mpr
    intro S hK hL
    let T : Subrepresentation X.obj.ρ := ⟨S, by
      intro m v hv
      rw [← X.joint_eq]
      exact (stable (ρ := X.compactAction) (σ := X.lieAction) S
        (fun k _ hw ↦ hK k _ hw) (fun Z _ hw ↦ hL Z _ hw)).apply_mem_toSubmodule m hv⟩
    let i := inclusion (X := X) T
    have : Mono i := mono_of_injective i (fun _ _ e ↦ Subtype.ext e)
    by_cases hi : i = 0
    · left
      apply eq_bot_iff.mpr
      intro x hx
      exact LinearMap.congr_fun (congrArg linear hi) (⟨x, hx⟩ : S)
    right
    have := isIso_of_mono_of_nonzero hi
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨y, hy⟩ := surjective i x
    exact hy ▸ y.property
  intro h
  let _ := h
  have hn := IsSimpleModule.nontrivial (jointActionAlgebra X.compactAction X.lieAction) X.V
  refine ⟨fun {Y} f hf ↦ ⟨?_, ?_⟩⟩
  · intro hi he
    obtain ⟨x, hx⟩ := exists_ne (0 : X.V)
    obtain ⟨y, hy⟩ := surjective f x
    exact hx (hy.symm.trans (LinearMap.congr_fun (congrArg linear he) y))
  intro he
  have hs := (isSimpleModule_jointActionModule_iff X.compactAction X.lieAction).mp h
  rcases hs (LinearMap.range (linear f)) (by
    rintro k _ ⟨y, rfl⟩
    exact ⟨Y.compactAction k y, group f k y⟩) (by
    rintro Z _ ⟨y, rfl⟩
    exact ⟨Y.lieAction Z y, lie f Z y⟩) with hzero | htop
  · exact (he (hom_ext (LinearMap.range_eq_bot.mp hzero))).elim
  have := epi_of_surjective f (LinearMap.range_eq_top.mp htop)
  exact isIso_of_mono_of_epi f

/-- A nonzero comparison onto a simple object exhibits it as a subquotient. -/
theorem IsSubquotient.of_nonzero {X Y : GK.{u} P} [Simple X]
    (f : Y ⟶ X) (hf : f ≠ 0) : X.IsSubquotient Y :=
  ⟨Y, 𝟙 Y, f, inferInstance, epi_of_nonzero_to_simple hf⟩

/-- A simple subquotient of a simple module is the whole module up to isomorphism. -/
theorem IsSubquotient.nonempty_iso {X Y : GK.{u} P} [Simple X] [Simple Y]
    (h : X.IsSubquotient Y) : Nonempty (X ≅ Y) := by
  obtain ⟨S, i, q, hi, hq⟩ := h
  have hq' : q ≠ 0 := by
    intro e
    exact id_nonzero X ((cancel_epi q).mp (by rw [Category.comp_id, comp_zero, e]))
  have hi' : i ≠ 0 := by
    intro e
    have hz : 𝟙 S = 0 := (cancel_mono i).mp (by rw [Category.id_comp, zero_comp, e])
    exact hq' ((Category.id_comp q).symm.trans (by rw [hz, zero_comp]))
  have := isIso_of_mono_of_nonzero hi'
  let := Simple.of_iso (asIso i)
  have := isIso_of_epi_of_nonzero hq'
  exact ⟨(asIso q).symm ≪≫ asIso i⟩

end Langlands.HarishChandra.GK

namespace Langlands.HarishChandra.HC

universe u
variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] {P : HarishChandraPair K g}

/-- The Serre subcategory contains every algebraic subobject of its objects. -/
theorem simple_iff (X : HC.{u} P) : Simple X ↔ Simple X.obj := by
  let F := (harishChandra.{u} P).ι
  constructor
  · intro h
    refine ⟨fun {Y} f hf ↦ ?_⟩
    let Z : HC.{u} P := ⟨Y, (harishChandra P).prop_of_mono f X.property⟩
    let i : Z ⟶ X := ObjectProperty.homMk f
    have := F.mono_of_mono_map (f := i) hf
    change IsIso (F.map i) ↔ F.map i ≠ 0
    rw [isIso_iff_of_reflects_iso i F, Simple.mono_isIso_iff_nonzero i,
      ne_eq, ne_eq, F.map_eq_zero_iff]
  intro h
  have := (harishChandra.{u} P).preservesKernels_ι
  let _ : Limits.PreservesFiniteLimits F :=
    Functor.preservesFiniteLimits_of_preservesKernels _
  let _ : Simple (F.obj X) := h
  exact F.simple_of_simple_obj X

end Langlands.HarishChandra.HC

namespace ClassicalFPP.Representations

open Langlands.HarishChandra

universe u
variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {X Y : Representations.{u} P}

theorem IsIrreducible.simple (h : X.IsIrreducible) : Simple X :=
  (GK.simple_iff X).mpr ((Representations.simple_iff X).mp h)

theorem IsIrreducible.injective (h : X.IsIrreducible) (f : X ⟶ Y) (hf : f ≠ 0) :
    Function.Injective (linearMap f) := by
  have := h.simple
  have := mono_of_nonzero_from_simple hf
  exact GK.injective f

theorem IsIrreducible.surjective (h : Y.IsIrreducible) (f : X ⟶ Y) (hf : f ≠ 0) :
    Function.Surjective (linearMap f) := by
  have := h.simple
  have := epi_of_nonzero_to_simple hf
  exact GK.surjective f

theorem IsSubquotient.toGK (h : Representations.IsSubquotient X Y) : GK.IsSubquotient X Y := by
  obtain ⟨S, i, q, hi, hq⟩ := h
  exact ⟨S, i, q, GK.mono_of_injective i hi, GK.epi_of_surjective q hq⟩

end ClassicalFPP.Representations
