import ClassicalFPP.ProductCompactTypes
import ClassicalFPP.RationalComoduleExact
import ClassicalFPP.RationalComoduleProduct

noncomputable section

open Representation WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct MonoidAlgebra

namespace ClassicalFPP

theorem coaction_of_injective
    {B G V W : Type*} [CommRing B] [HopfAlgebra ℂ B] [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ε : G →* WithConv (B →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k => (ε k).ofConv)
    (c : TauCeti.Comodule ℂ B W) (ρ : Representation ℂ G V)
    (f : IntertwiningMap ρ ((pointRepresentation c).comp ε))
    (hf : Function.Injective f) :
    ∃ d : TauCeti.Comodule ℂ B V, ∀ k v, atPoint (ε k).ofConv d v = ρ k v := by
  let S := subcomoduleOfSeparatingPoints (fun k => (ε k).ofConv) hε c
    (LinearMap.range f.toLinearMap) (by
      rintro k _ ⟨v, rfl⟩
      exact ⟨ρ k v, f.isIntertwining _ _ k v⟩)
  let e : V ≃ₗ[ℂ] S := LinearEquiv.ofInjective f.toLinearMap hf
  let d := transport S.instComodule e
  let _ := c
  let _ := S.instComodule
  let _ := d
  have hn : f.toLinearMap.rTensor B ∘ₗ d.coact = c.coact ∘ₗ f.toLinearMap :=
    (S.subtype.comp (transportHom S.instComodule e)).map_coact
  refine ⟨d, fun k v => hf ?_⟩
  exact (atPoint_natural (ε k).ofConv f.toLinearMap hn v).symm.trans
    (f.isIntertwining _ _ k v).symm

/-- An equivariant quotient of a rational representation inherits
the rational coaction from its point-stable kernel. -/
theorem coaction_of_surjective
    {B G V W : Type*} [CommRing B] [HopfAlgebra ℂ B] [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ε : G →* WithConv (B →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k => (ε k).ofConv)
    (c : TauCeti.Comodule ℂ B W) (ρ : Representation ℂ G V)
    (f : IntertwiningMap ((pointRepresentation c).comp ε) ρ)
    (hf : Function.Surjective f) :
    ∃ d : TauCeti.Comodule ℂ B V, ∀ k v, atPoint (ε k).ofConv d v = ρ k v := by
  let S := subcomoduleOfSeparatingPoints (fun k ↦ (ε k).ofConv) hε c f.toLinearMap.ker
    (fun k z hz ↦ LinearMap.mem_ker.mpr (by
      change f (((pointRepresentation c).comp ε) k z) = 0
      rw [f.isIntertwining]
      change ρ k (f.toLinearMap z) = 0
      rw [LinearMap.mem_ker.mp hz, map_zero]))
  letI := c
  let q := quotientMap S
  let d := quotient S
  let E : (W ⧸ S.carrier) ≃ₗ[ℂ] V := f.toLinearMap.quotKerEquivOfSurjective hf
  let D := transport d E.symm
  refine ⟨D,fun k v ↦ ?_⟩
  obtain ⟨x,rfl⟩ := hf v
  have he (w : W) : E.symm (f w) = q w := E.symm_apply_apply (q w)
  apply E.symm.injective
  change E.symm (atPoint (ε k).ofConv D (f x)) = E.symm (ρ k (f x))
  rw [← f.isIntertwining, he]
  have hnat := atPoint_natural (ε k).ofConv E.symm.toLinearMap
    (transportHom d E.symm).map_coact (f x)
  change atPoint (ε k).ofConv d (E.symm (f x)) =
    E.symm (atPoint (ε k).ofConv D (f x)) at hnat
  rw [← hnat, he]
  exact atPoint_natural (ε k).ofConv q.toLinearMap q.map_coact x

/-- The rational compact factor used in Corollary 10.2 is recovered from
an equivariant injection into a rational representation. -/
theorem exists_compactType_of_injective
    {A G V W : Type*} [CommRing A] [HopfAlgebra ℝ A] [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (ε : G →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k => (ε k).ofConv)
    (c : RationalRepresentation A W) (ρ : Representation ℂ G V) [IsIrreducible ρ]
    (f : IntertwiningMap ρ ((pointRepresentation c).comp ε))
    (hf : Function.Injective f) :
    ∃ τ : CompactType A, Nonempty (Representation.Equiv
      ((pointRepresentation τ.action).comp ε) ρ) := by
  obtain ⟨d, hd⟩ := coaction_of_injective ε hε c ρ f hf
  let e := (Module.finBasis ℂ V).equivFun.symm
  let d₀ := transport d e
  let E : Representation.Equiv ((pointRepresentation d₀).comp ε) ρ :=
    Representation.Equiv.mk e (fun k => LinearMap.ext fun v =>
      (atPoint_natural (ε k).ofConv e.toLinearMap (transportHom d e).map_coact v).symm.trans
        (hd k (e v)))
  let π : Representation ℂ G (Fin (Module.finrank ℂ V) → ℂ) :=
    (pointRepresentation d₀).comp ε
  let : IsIrreducible π := irreducible_of_representationEquiv E
  let : Nontrivial π.asModule := IsSimpleModule.nontrivial ℂ[G] π.asModule
  let : Nontrivial (Fin (Module.finrank ℂ V) → ℂ) := π.asModuleEquiv.symm.toEquiv.nontrivial
  let _ := d₀
  let : IsSimpleOrder (TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] A) (Fin (Module.finrank ℂ V) → ℂ)) :=
    (OrderIso.isSimpleOrder_iff (restrictionSubrepresentationOrderIso ε hε d₀)).mpr
      (inferInstance : IsIrreducible π)
  exact ⟨⟨Module.finrank ℂ V, d₀, ⟨inferInstance, fun S => eq_bot_or_eq_top S⟩⟩, ⟨E⟩⟩

end ClassicalFPP
