import ClassicalFPP.RationalCompactForms
import ClassicalFPP.RationalIsotypicExhaustion

noncomputable section

open WithConv
open scoped TensorProduct

namespace ClassicalFPP.CompactType

open RationalComodule

variable {K A₀ V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [CommRing A₀] [HopfAlgebra ℝ A₀] [AddCommGroup V] [Module ℂ V]

/-- Every sum of full rational compact-type spaces has nondegenerate invariant restriction. -/
theorem isotypic_sum_nondegenerate_of_compactPoints (I : CompactType A₀ → Prop)
    (ρ : RationalRepresentation A₀ V)
    (ε : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
    (hc : ∀ a : ℂ ⊗[ℝ] A₀, Continuous fun k ↦ (ε k).ofConv a)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : b.Nondegenerate) (hs : b.IsSymm)
    (hinv : ∀ k v w, b (atPoint (ε k).ofConv ρ v) (atPoint (ε k).ofConv ρ w) = b v w) :
    let W := ⨆ τ : CompactType A₀, ⨆ (_ : I τ), τ.isotypic ρ
    (b.domRestrict₁₂ W W).Nondegenerate := by
  let := ρ
  let W := ⨆ τ : CompactType A₀, ⨆ (_ : I τ), τ.isotypicComodule ρ
  have hW : W.toSubmodule = ⨆ τ : CompactType A₀, ⨆ (_ : I τ), τ.isotypic ρ := by
    simp only [W, TauCeti.Subcomodule.iSup_toSubmodule, isotypicComodule_toSubmodule]
  let ξ := (pointRepresentation ρ).comp ε
  let : Representation.IsSemisimpleRepresentation ξ := restriction_semisimple ε hε
    (CompactHecke.isLinearlyReductive_of_compactPoints ε hc hε) ρ
  let R := restrictionSubrepresentationOrderIso ε hε ρ W
  obtain ⟨C, hC⟩ := exists_isCompl R
  have htop : W.toSubmodule ⊔ C.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hC.sup_eq_top
  have horth (c : C.toSubmodule) : W.toSubmodule ≤ LinearMap.ker (b c.val) := by
    rw [hW]
    refine iSup_le fun τ ↦ iSup_le fun hτ ↦ ?_
    intro x hx
    let := τ.action
    let δ := (pointRepresentation τ.action).comp ε
    let : Representation.IsIrreducible δ := restriction_irreducible ε hε τ.action τ.simple
    have he : ClassicalFPP.isotypic δ ξ = τ.isotypic ρ :=
      (restriction_isotypic ε hε τ.action ρ).trans (τ.evaluation_range ρ)
    have hle : isotypicSubrepresentation δ ξ ≤ R := by
      intro y hy
      change y ∈ W.toSubmodule
      rw [hW]
      exact (le_iSup (fun σ : CompactType A₀ ↦ ⨆ (_ : I σ), σ.isotypic ρ) τ)
        ((le_iSup (fun _ : I τ ↦ τ.isotypic ρ) hτ) (he ▸ hy))
    obtain ⟨p, hp, hpinv, hpos⟩ := exists_positive_invariant_form_of_compactPoints ε hc τ.action
    exact disjoint_isotypic_pairing_zero δ ξ p hp hpos hpinv b hinv C
      (hC.disjoint.symm.mono_right hle) c x (he.symm ▸ hx)
  change (b.domRestrict₁₂ _ _).Nondegenerate
  rw [← hW]
  have hr : (b.domRestrict₁₂ W.toSubmodule W.toSubmodule).SeparatingRight := by
    intro x hx
    apply Subtype.ext
    apply hb.2 x.val
    intro v
    have hv : v ∈ W.toSubmodule ⊔ C.toSubmodule := by rw [htop]; exact Submodule.mem_top
    obtain ⟨i, hi, c, hc, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add, LinearMap.add_apply, show b i x.val = 0 from hx ⟨i, hi⟩,
      show b c x.val = 0 from horth ⟨c, hc⟩ x.property, add_zero]
  exact ⟨fun x hx ↦ hr x fun y ↦ (hs.domRestrict _).eq_iff.mp (hx y), hr⟩

end ClassicalFPP.CompactType
