import SharedGK.Modules.Coordinates
import SharedGK.Subquotients.FiniteSources

/-! Admissibility, finite generation and simplicity in coordinates. -/

noncomputable section

open Langlands.RealCoveringGroups TauCeti.Comodule TauCeti.Subcomodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g V W : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Tests on simple comodules in a choice of basis. -/
def FiniteTypeMultiplicities (c : TauCeti.Comodule ℂ A V) : Prop :=
  letI := c
  ∀ (n : ℕ) (d : TauCeti.Comodule ℂ A (Fin n → ℂ)), letI := d
    (Nontrivial (Fin n → ℂ) ∧
      ∀ S : TauCeti.Subcomodule ℂ A (Fin n → ℂ), S = ⊥ ∨ S = ⊤) →
    Module.Finite ℂ (Hom ℂ A (Fin n → ℂ) V)

/-- A test for simplicity on subspaces without choosing an acting algebra. -/
def JointlySimple (c : TauCeti.Comodule ℂ A V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  letI := c
  Nontrivial V ∧ ∀ S : TauCeti.Subcomodule ℂ A V,
    (∀ Y v, v ∈ S → σ Y v ∈ S) → S = ⊥ ∨ S = ⊤

theorem simple_iff_jointlySimple {K : Type*} [Group K]
    (p : K → A →ₐ[ℂ] ℂ) (hp : Function.Surjective p) (hs : AlgebraicPointsSeparate A)
    (c : TauCeti.Comodule ℂ A V) (ρ : Representation ℂ K V)
    (he : ∀ k v, ρ k v = atPoint (p k) c v) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) :
    IsSimpleModule (jointActionAlgebra ρ σ) V ↔ JointlySimple c σ := by
  let _ := c
  constructor
  · intro h
    let _ : Nontrivial V := IsSimpleModule.nontrivial (jointActionAlgebra ρ σ) V
    refine ⟨inferInstance, fun S hLie ↦ ?_⟩
    have simpV := (isSimpleModule_jointActionModule_iff ρ σ).mp h
    rcases simpV S.toSubmodule (fun k v hw ↦ by
        change ρ k v ∈ S.toSubmodule
        rw [he]
        exact S.rid_lTensor_coact_mem (p k).toLinearMap hw) hLie with hb | ht
    · exact Or.inl (toSubmodule_eq_bot.mp hb)
    · exact Or.inr (toSubmodule_eq_top.mp ht)
  intro h
  let _ := h.1
  apply (isSimpleModule_jointActionModule_iff ρ σ).mpr
  intro S hK hL
  let T := subcomoduleOfAlgebraicPoints hs c S (by
    intro p v hv
    obtain ⟨k, rfl⟩ := hp p
    rw [← he]
    exact hK k v hv)
  exact (h.2 T hL).imp (congrArg TauCeti.Subcomodule.toSubmodule)
    (congrArg TauCeti.Subcomodule.toSubmodule)

namespace GKCoordinates.Presentation

variable {P : GKCoordinates A g} (R : Presentation P)

theorem exists_coaction {τ : Representation ℂ R.K V} (h : R.pair.group.IsRational τ) :
    ∃ c : TauCeti.Comodule ℂ A V, R.action c = τ := by
  obtain ⟨d, rfl, _⟩ := ABPTV.rational_iff_unique_coaction.mp h
  let _ := d
  let c : TauCeti.Comodule ℂ A V := Corestrict R.coord.symm.toBialgHom.toCoalgHom
  refine ⟨c, MonoidHom.ext fun k ↦ LinearMap.ext fun v ↦ ?_⟩
  rw [R.action_apply]
  change LinearMap.tensorComponent (R.point k).toLinearMap
    (TensorProduct.map LinearMap.id R.coord.symm.toBialgHom.toCoalgHom.toLinearMap (d.coact v)) = _
  rw [LinearMap.tensorComponent_map, LinearMap.id_apply]
  have e : (R.point k).toLinearMap.comp R.coord.symm.toBialgHom.toCoalgHom.toLinearMap =
      (R.pair.group.point k).toLinearMap := by
    apply LinearMap.ext
    intro a
    exact congrArg (R.pair.group.point k) (R.coord.apply_symm_apply a)
  rw [e]
  rfl

theorem colinear_iff (c : TauCeti.Comodule ℂ A V) (d : TauCeti.Comodule ℂ A W)
    (f : V →ₗ[ℂ] W) :
    f.rTensor A ∘ₗ c.coact = d.coact ∘ₗ f ↔
      ∀ k v, f (R.action c k v) = R.action d k (f v) := by
  constructor
  · intro h k v
    rw [R.action_apply, R.action_apply]
    exact (atPoint_natural (R.point k) f h v).symm
  intro h
  apply colinear_of_algebraicPoints R.separates
  intro p v
  obtain ⟨k, rfl⟩ := R.point_surjective p
  simpa only [R.action_apply] using h k v

def homEquiv (c : TauCeti.Comodule ℂ A V) (d : TauCeti.Comodule ℂ A W) :
    letI := c
    letI := d
    Hom ℂ A V W ≃ₗ[ℂ] (R.action c).IntertwiningMap (R.action d) := by
  letI := c
  letI := d
  exact
    { toFun := fun f ↦ ⟨f.toLinearMap, fun k ↦ LinearMap.ext fun v ↦
        (R.colinear_iff c d f.toLinearMap).mp f.map_coact k v⟩
      invFun := fun f ↦ ⟨f.toLinearMap, (R.colinear_iff c d f.toLinearMap).mpr
        (fun k v ↦ f.isIntertwining _ _ k v)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

theorem multiplicities_iff (c : TauCeti.Comodule ℂ A V) :
    R.pair.group.FiniteMultiplicities (R.action c) ↔ FiniteTypeMultiplicities c := by
  let _ := c
  constructor
  · intro h n d hd
    let _ := d
    let _ := hd.1
    have hi : Representation.IsIrreducible (R.action d) := by
      let _ : Nontrivial (Subrepresentation (R.action d)) :=
        ⟨⟨⊥, ⊤, fun h ↦ bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩⟩
      refine ⟨?_⟩
      intro S
      let T := subcomoduleOfAlgebraicPoints R.separates d S.toSubmodule (by
        intro p v hv
        obtain ⟨k, rfl⟩ := R.point_surjective p
        rw [← R.action_apply]
        exact S.apply_mem_toSubmodule k hv)
      rcases hd.2 T with hb | ht
      · have hb' := congrArg TauCeti.Subcomodule.toSubmodule hb
        exact Or.inl (Subrepresentation.toSubmodule_injective hb')
      · have ht' := congrArg TauCeti.Subcomodule.toSubmodule ht
        exact Or.inr (Subrepresentation.toSubmodule_injective ht')
    let _ := h _ (R.action d) (ABPTV.rational _ _) hi
    exact Module.Finite.equiv (R.homEquiv d c).symm
  intro h T _ _ _ τ hτ _
  obtain ⟨e, rfl⟩ := R.exists_coaction hτ
  let _ := e
  let _ := finite_hom_finite_source c h T e
  exact Module.Finite.equiv (R.homEquiv e c)

theorem simple_iff (c : TauCeti.Comodule ℂ A V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) :
    IsSimpleModule (jointActionAlgebra (R.action c) σ) V ↔ JointlySimple c σ :=
  simple_iff_jointlySimple R.point R.point_surjective R.separates c (R.action c)
    (R.action_apply c) σ

end GKCoordinates.Presentation
end ClassicalFPP
