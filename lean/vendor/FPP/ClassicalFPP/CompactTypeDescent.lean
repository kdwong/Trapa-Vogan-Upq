import ClassicalFPP.CompactTypeInflation
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

section Morphisms

variable {C M N : Type*} [CommRing C] [HopfAlgebra ℂ C]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- A nonzero comodule homomorphism from a simple comodule is injective. -/
theorem simple_hom_injective
    (c : TauCeti.Comodule ℂ C M) (d : TauCeti.Comodule ℂ C N)
    (hs : letI := c; ∀ S : TauCeti.Subcomodule ℂ C M, S = ⊥ ∨ S = ⊤)
    (f : letI := c; letI := d; Hom ℂ C M N) (hf : f.toLinearMap ≠ 0) :
    Function.Injective f := by
  let _ := c
  let _ := d
  let K := LinearMap.ker f.toLinearMap
  have hex : Function.Exact K.subtype f.toLinearMap := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
  let S : TauCeti.Subcomodule ℂ C M := TauCeti.Subcomodule.ofSubmodule K (by
    intro m hm
    apply (Module.Flat.rTensor_exact C hex (c.coact m)).mp
    change TensorProduct.map f.toLinearMap LinearMap.id (c.coact m) = 0
    rw [f.map_coact_apply, show f m = 0 from hm, map_zero])
  rcases hs S with hS | hS
  · exact LinearMap.ker_eq_bot.mp (TauCeti.Subcomodule.toSubmodule_eq_bot.mpr hS)
  · exfalso
    apply hf
    apply LinearMap.ext
    intro m
    have hm : m ∈ S := hS.symm ▸ TauCeti.Subcomodule.mem_top m
    exact hm

private theorem comodule_eq_of_injective_map
    (c₁ c₂ : TauCeti.Comodule ℂ C M) (d : TauCeti.Comodule ℂ C N)
    (f : M →ₗ[ℂ] N) (hf : Function.Injective f)
    (h₁ : (f.rTensor C).comp c₁.coact = d.coact.comp f)
    (h₂ : (f.rTensor C).comp c₂.coact = d.coact.comp f) : c₁ = c₂ := by
  apply TauCeti.Comodule.ext
  apply LinearMap.ext
  intro m
  apply Module.Flat.rTensor_preserves_injective_linearMap f hf
  exact (LinearMap.congr_fun h₁ m).trans (LinearMap.congr_fun h₂ m).symm

end Morphisms

variable {A₁ A₂ U : Type*} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [AddCommGroup U] [Module ℂ U]

private theorem compactType_eq_of_action_eq (σ : CompactType A₂)
    (d : RationalRepresentation A₂ (Fin σ.dim → ℂ))
    (hs : letI := d; Nontrivial (Fin σ.dim → ℂ) ∧
      ∀ S : TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] A₂) (Fin σ.dim → ℂ), S = ⊥ ∨ S = ⊤)
    (hd : d = σ.action) : (⟨σ.dim, d, hs⟩ : CompactType A₂) = σ := by
  cases σ
  cases hd
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Every rational compact type occurring in an inflated module descends
to a downstairs compact type occurring in the original module. -/
theorem compactType_descends_of_occurs_corestrict
    (φ : (ℂ ⊗[ℝ] A₁) →ₗc[ℂ] (ℂ ⊗[ℝ] A₂)) (hφ : Function.Injective φ)
    (c : RationalRepresentation A₁ U) (σ : CompactType A₂)
    (hσ : σ.Occurs (corestrictRationalComodule φ c)) :
    ∃ τ : CompactType A₁, τ.Occurs c ∧ corestrictCompactType φ hφ τ = σ := by
  let _ := c
  let _ := corestrictRationalComodule φ c
  let _ := σ.action
  obtain ⟨f, hf⟩ := hσ
  let fl := f.toLinearMap
  have hfl := simple_hom_injective σ.action (corestrictRationalComodule φ c) σ.simple.2 f hf
  have hfc := f.map_coact
  let S := f.range
  let T := (corestrictSubcomoduleOrderIso φ hφ c).symm S
  let l : (Fin σ.dim → ℂ) →ₗ[ℂ] T :=
    fl.codRestrict T.toSubmodule (fun v => f.mem_range_self v)
  have hl : Function.Bijective l := by
    constructor
    · intro u v h
      exact hfl (congrArg Subtype.val h)
    · intro t
      have ht : t.val ∈ S := t.property
      obtain ⟨v, hv⟩ := Hom.mem_range.mp ht
      exact ⟨v, Subtype.ext hv⟩
  let e := LinearEquiv.ofBijective l hl
  let d := transport T.instComodule e
  let _ := d
  let g := T.subtype.comp (transportHom T.instComodule e)
  have hg : g.toLinearMap = fl := rfl
  let _ := corestrictRationalComodule φ d
  let gu := corestrictHom φ g
  have hgu := gu.map_coact
  have hd : corestrictRationalComodule φ d = σ.action :=
    comodule_eq_of_injective_map _ _ (corestrictRationalComodule φ c) fl hfl
      (by simpa only [gu, corestrictHom_toLinearMap, hg, LinearMap.rTensor_def] using hgu) hfc
  have hs : ∀ R : TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] A₁) (Fin σ.dim → ℂ),
      R = ⊥ ∨ R = ⊤ := by
    let E := corestrictSubcomoduleOrderIso φ hφ d
    have hu : letI := corestrictRationalComodule φ d
        ∀ R : TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] A₂) (Fin σ.dim → ℂ), R = ⊥ ∨ R = ⊤ := by
      rw [hd]
      exact σ.simple.2
    intro R
    rcases hu (E R) with h | h
    · left
      apply E.injective
      simpa only [E.map_bot] using h
    · right
      apply E.injective
      simpa only [E.map_top] using h
  let τ : CompactType A₁ := ⟨σ.dim, d, σ.simple.1, hs⟩
  refine ⟨τ, ⟨g, by simpa only [hg] using hf⟩, ?_⟩
  exact compactType_eq_of_action_eq σ (corestrictRationalComodule φ d)
    (corestrictCompactType φ hφ τ).simple hd

end ClassicalFPP
