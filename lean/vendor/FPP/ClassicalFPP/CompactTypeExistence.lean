import ClassicalFPP.RationalComoduleProduct
import ClassicalFPP.RationalFirstLevel

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

open RationalComodule TauCeti.Subcomodule

variable {A₀ V : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [AddCommGroup V] [Module ℂ V]

/-- An occurring compact type has a nonzero full isotypic space. -/
theorem CompactType.isotypic_nontrivial_of_occurs (τ : CompactType A₀)
    (c : RationalRepresentation A₀ V) (hτ : τ.Occurs c) : Nontrivial (τ.isotypic c) := by
  let := τ.action
  let := c
  obtain ⟨f, hf⟩ := hτ
  have hf' : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  obtain ⟨v, hv⟩ := hf'
  have hfv : f v ∈ τ.isotypic c :=
    (le_iSup (fun f : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin τ.dim → ℂ) V ↦
      LinearMap.range f.toLinearMap) f) ⟨v, rfl⟩
  exact nontrivial_of_ne ⟨f v, hfv⟩ 0 (fun h ↦ hv (congrArg Subtype.val h))

/-- Every nonzero rational representation contains a compact type on a coordinate vector space. -/
theorem exists_occurring_compactType [Nontrivial V] (c : RationalRepresentation A₀ V) :
    ∃ τ : CompactType A₀, τ.Occurs c := by
  let := c
  let : Nontrivial (TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] A₀) V) :=
    ⟨⟨⊥, ⊤, fun h ↦ bot_ne_top (congrArg TauCeti.Subcomodule.toSubmodule h)⟩⟩
  obtain ⟨S, hS⟩ := IsAtomic.exists_atom (TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] A₀) V)
  let := S.instComodule
  let : Module.Finite ℂ S := finite_of_isAtom hS
  obtain ⟨v, hv, hv0⟩ := ne_bot_iff.mp hS.1
  let : Nontrivial S := nontrivial_of_ne ⟨v, hv⟩ 0 (fun h ↦ hv0 (congrArg Subtype.val h))
  let n := Module.finrank ℂ S
  let e : (Fin n → ℂ) ≃ₗ[ℂ] S := (Module.finBasis ℂ S).equivFun.symm
  let d := transport S.instComodule e
  let := d
  let F := S.subtype.comp (transportHom S.instComodule e)
  have hF : Function.Injective F.toLinearMap := fun x y h ↦ e.injective (Subtype.ext h)
  have hsimp : ∀ T : TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] A₀) (Fin n → ℂ), T = ⊥ ∨ T = ⊤ := by
    intro T
    have hle : T.map F ≤ S := map_le_iff.mpr fun u _ ↦ (e u).property
    rcases hS.le_iff.mp hle with hT | hT
    · left
      apply TauCeti.Subcomodule.ext
      intro u
      refine ⟨fun hu ↦ ?_, fun hu ↦ mem_bot.mp hu ▸ T.carrier.zero_mem⟩
      apply mem_bot.mpr
      apply hF
      have hFu := mem_map_of_mem F hu
      rw [hT, mem_bot] at hFu
      change F.toLinearMap u = 0 at hFu
      exact hFu.trans (map_zero F.toLinearMap).symm
    · right
      apply TauCeti.Subcomodule.ext
      intro u
      refine ⟨fun _ ↦ mem_top u, fun _ ↦ ?_⟩
      have hFu : F u ∈ T.map F := by rw [hT]; exact (e u).property
      obtain ⟨w, hw, hwu⟩ := mem_map.mp hFu
      exact hF hwu ▸ hw
  let : Nontrivial (Fin n → ℂ) := e.toEquiv.nontrivial
  refine ⟨⟨n, d, inferInstance, hsimp⟩, F, ?_⟩
  intro h
  have hz := LinearMap.congr_fun h (e.symm ⟨v, hv⟩)
  apply hv0
  change (e (e.symm ⟨v, hv⟩)).val = 0 at hz
  simpa only [e.apply_symm_apply] using hz

end ClassicalFPP
