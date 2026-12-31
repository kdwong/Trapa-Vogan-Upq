import Upq.ProductPieri
import Upq.PieriTwice
import Upq.CompactSpectrum

/-! # The contribution of a given compact type in C* ⊗ C ⊗ X -/

noncomputable section
open ClassicalFPP
namespace Upq.Compact
open Upq.TensorPair

variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {E : Action p q V} {S : Submodule ℂ V} {μ δ : Dominant p q} {i j : Index p q}

def contribution (E : Action p q V) (δ : Dominant p q) (S : Submodule ℂ V) :=
  weightSpace (coupled E) δ (copies (Index p q) (copies (Index p q) S))

theorem positive_middle (he : δ.val = transfer μ.val j i) (hne : i ≠ j) :
    ∃ ν, ν.val = singleChange μ.val j 1 ∧ Step 1 μ ν ∧ Step (-1) ν δ ∧
      ∀ γ, Step 1 μ γ → Step (-1) γ δ → γ = ν := by
  have hd := separate_dominance μ hne (he ▸ δ.property)
  refine ⟨⟨_,hd.2⟩,rfl,⟨j,rfl⟩,⟨i,he.trans (singles_transfer' _ _ _).symm⟩,?_⟩
  exact fun γ h h' ↦ Subtype.ext (h.positive_then_negative h' hne he)

theorem negative_middle (he : δ.val = transfer μ.val j i) (hne : i ≠ j) :
    ∃ ν, ν.val = singleChange μ.val i (-1) ∧ Step (-1) μ ν ∧ Step 1 ν δ ∧
      ∀ γ, Step (-1) μ γ → Step 1 γ δ → γ = ν := by
  have hd := separate_dominance μ hne (he ▸ δ.property)
  refine ⟨⟨_,hd.1⟩,rfl,⟨i,rfl⟩,⟨j,he.trans (singles_transfer _ _ _).symm⟩,?_⟩
  exact fun γ h h' ↦ Subtype.ext (h.negative_then_positive h' hne he)

/-- A nonzero root change contributes exactly one copy of the original
multiplicity space. -/
theorem contribution_equiv (hE : Rational E) (hs : Pure E μ S)
    (he : δ.val = transfer μ.val j i) (hne : i ≠ j) :
    Nonempty (weightSpace E μ S ≃ₗ[ℂ] contribution E δ S) := by
  obtain ⟨ν,_,h₁,h₂,hu⟩ := positive_middle he hne
  exact pieri_twice (External.compactPieri hE).2 (External.compactPieri hE.defining_rep).1
    hE.defining_rep hs hs.1.defining_copies (fun _ h ↦ h.dual_map) h₁ h₂ hu

theorem row_type (hE : Rational E) (hs : Pure E μ S)
    (he : δ.val = transfer μ.val j i) (hne : i ≠ j)
    {v} (hv : v ∈ contribution E δ S) :
    ∃ ν : Dominant p q, ν.val = singleChange μ.val j 1 ∧
      ∀ k, v k ∈ isotype (defining E) ν := by
  obtain ⟨ν,hn,_,_,hu⟩ := positive_middle he hne
  have heq := unique_intermediate (External.compactPieri hE).2
    (External.compactPieri hE.defining_rep).1 hE.defining_rep hs hs.1.defining_copies
    (fun _ h ↦ h.dual_map) hu
  unfold contribution coupled at hv
  rw [heq] at hv
  exact ⟨ν,hn,fun k ↦ (hv.2 k).1⟩

theorem column_type (hE : Rational E) (hs : Pure E μ S)
    (he : δ.val = transfer μ.val j i) (hne : i ≠ j)
    {v} (hv : v ∈ contribution E δ S) :
    ∃ ν : Dominant p q, ν.val = singleChange μ.val i (-1) ∧
      ∀ k, transpose v k ∈ isotype (dual E) ν := by
  obtain ⟨ν,hn,_,_,hu⟩ := negative_middle he hne
  have heq := unique_intermediate (External.compactPieri hE).1
    (External.compactPieri hE.dual_rep).2 hE.dual_rep hs hs.1.dual_copies
    (fun _ h ↦ h.defining_map) hu
  have hv' : transpose v ∈ weightSpace (defining (dual E)) δ
      (copies (Index p q) (copies (Index p q) S)) :=
    ⟨(transpose_equivariant E).map_highest hv.1,fun k l ↦ hv.2 l k⟩
  rw [heq] at hv'
  exact ⟨ν,hn,fun k ↦ (hv'.2 k).1⟩

end Upq.Compact

namespace Upq.Datum
open Upq.Compact TensorPair

variable (D : Datum)

abbrev ArraySpace := Space (Index D.p D.q) D.X.V
abbrev tensorForm := traceForm (Index D.p D.q) D.H.toForm
abbrev tensorHighest (δ : D.Weight) := highest (coupled D.unitAction) δ
abbrev component (δ μ : D.Weight) := contribution D.unitAction δ (D.G.space D.X μ)

theorem component_line {δ : D.Weight} {i j : Index D.p D.q}
    (he : δ.val = transfer D.τ.val j i) (hne : i ≠ j) :
    Module.finrank ℂ (D.component δ D.τ) = 1 := by
  obtain ⟨L⟩ := contribution_equiv D.rational (D.space_pure D.τ) he hne
  have heq : weightSpace D.unitAction D.τ (D.G.space D.X D.τ) = highest D.unitAction D.τ := by
    unfold weightSpace
    rw [D.space_eq, inf_eq_left.mpr (highest_le _ _)]
  change Module.finrank ℂ (contribution D.unitAction δ (D.G.space D.X D.τ)) = _
  rw [← L.finrank_eq, heq, D.lowest_line]

end Upq.Datum
