import Upq.GramQuotient

/-! # A simultaneous equation modulo the radicals of two forms -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem solve_on_image {S : Submodule ℂ V} {A B : Module.End ℂ V}
    (hs : ∀ x ∈ S, A x ∈ S) (h : ∀ x ∈ S, B (A x) = 0 → B x = 0)
    {v : V} (hv : v ∈ S) : ∃ x ∈ S, B (A x) = B v := by
  let P := B.comp S.subtype
  let Q := P.comp (A.restrict hs)
  have h₁ : ker Q ≤ ker P := fun x hx ↦ h x.val x.property hx
  have h₂ : range Q ≤ range P := LinearMap.range_comp_le_range _ _
  have he : range Q = range P := by
    apply Submodule.eq_of_le_of_finrank_le h₂
    have := Submodule.finrank_mono h₁
    have hp := P.finrank_range_add_finrank_ker
    have hq := Q.finrank_range_add_finrank_ker
    omega
  obtain ⟨x,hx⟩ := (show B v ∈ range Q by rw [he]; exact ⟨⟨v,hv⟩,rfl⟩)
  exact ⟨x.val,x.property,hx⟩

theorem solve_generators {I : Type} {A B : Module.End ℂ V} (f : I → V)
    (hs : ∀ i, A (f i) ∈ Submodule.span ℂ (Set.range f))
    (hk : ∀ x ∈ Submodule.span ℂ (Set.range f), B (A x) = 0 → B x = 0)
    (i : I) : ∃ x ∈ Submodule.span ℂ (Set.range f), B (A x) = B (f i) := by
  apply solve_on_image _ hk (Submodule.subset_span (Set.mem_range_self i))
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨j,rfl⟩ := h; exact hs j
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul a x _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
end Upq.Hermitian
