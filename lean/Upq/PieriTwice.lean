import Upq.CompactTensor
import Upq.Steps

/-! # Pieri's rule with a unique intermediate highest weight -/

noncomputable section
open ClassicalFPP Finset
namespace Upq.Compact
open TensorPair

variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {E : Action p q V} {F : Action p q (Index p q → V)}
    {G : Action p q (Space (Index p q) V)}
    {S : Submodule ℂ V} {μ ν δ : Dominant p q} {d e : ℤ}

/-- The ν-isotypic part of the first tensor. -/
def intermediate (F : Action p q (Index p q → V)) (ν : Dominant p q) (S : Submodule ℂ V) :=
  isotype F ν ⊓ copies (Index p q) S

theorem intermediate_pure (ν : Dominant p q) (h : Stable F (copies (Index p q) S)) :
    Pure F ν (intermediate F ν S) :=
  ⟨fun a b hab x hx ↦ ⟨isotype_stable F ν a b hab x hx.1,h a b hab x hx.2⟩,inf_le_left⟩

theorem intermediate_highest :
    weightSpace F ν (intermediate F ν S) = weightSpace F ν (copies (Index p q) S) := by
  unfold intermediate weightSpace
  rw [← inf_assoc, inf_eq_left.mpr (highest_le _ _)]

theorem Pieri.necessary (h : Pieri E F d) (hs : Pure E μ S)
    {x} (hx : x ∈ weightSpace F ν (copies (Index p q) S)) (h0 : x ≠ 0) : Step d μ ν := by
  by_contra hn
  rw [(h μ ν S hs).2 hn, Submodule.mem_bot] at hx
  exact h0 hx

theorem Pieri.isotype_step (h : Pieri E F d) (hf : Rational F) (hs : Pure E μ S)
    (hst : Stable F (copies (Index p q) S))
    {x} (hx : x ∈ intermediate F ν S) (h0 : x ≠ 0) : Step d μ ν := by
  obtain ⟨R⟩ := External.compactResolution hf
  have hne : intermediate F ν S ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨x,hx,h0⟩
  obtain ⟨y,hy,hv,hn⟩ := R.highest_in ν _ (intermediate_pure ν hst).1 inf_le_left hne
  exact h.necessary hs (ν := ν) (x := y) ⟨hv,hy.2⟩ hn

/-- Resolution of the first tensor followed by the second Pieri rule.
If the intermediate highest weight is forced, every slice of a highest
vector belongs to the corresponding isotypic submodule. -/
theorem unique_intermediate (h₁ : Pieri E F d) (h₂ : Pieri F G e)
    (hf : Rational F) (hs : Pure E μ S) (hst : Stable F (copies (Index p q) S))
    (hmap : ∀ L, Intertwines F F L → Intertwines G G (L.compLeft (Index p q)))
    (hunique : ∀ γ, Step d μ γ → Step e γ δ → γ = ν) :
    weightSpace G δ (copies (Index p q) (copies (Index p q) S)) =
      weightSpace G δ (copies (Index p q) (intermediate F ν S)) := by
  classical
  obtain ⟨R⟩ := External.compactResolution hf
  apply le_antisymm
  · intro x hx
    refine ⟨hx.1, fun i ↦ ⟨?_, hx.2 i⟩⟩
    have van (γ : Dominant p q) (hne : γ ≠ ν) : R.proj γ (x i) = 0 := by
      by_contra hi
      let y := (R.proj γ).compLeft (Index p q) x
      have hy (j : Index p q) : y j ∈ intermediate F γ S :=
        ⟨R.mem γ _,R.natural γ _ hst _ (hx.2 j)⟩
      have h0 : y ≠ 0 := fun h ↦ hi (congrFun h i)
      have hw : y ∈ highest G δ := (hmap _ (R.equivariant γ)).map_highest hx.1
      exact hne (hunique γ (h₁.isotype_step hf hs hst (hy i) hi)
        (h₂.necessary (intermediate_pure _ hst) (ν := δ) (x := y) ⟨hw,hy⟩ h0))
    obtain ⟨t,ht⟩ := R.expansion (x i)
    have he := ht (insert ν t) (subset_insert _ _)
    rw [sum_eq_single_of_mem ν (mem_insert_self _ _) (fun γ _ hn ↦ van γ hn)] at he
    exact he ▸ R.mem ν (x i)
  · intro x hx
    exact ⟨hx.1,fun j ↦ (hx.2 j).2⟩

/-- Both Pieri multiplicity spaces are identified with the original
one, including its full multiplicity. -/
theorem pieri_twice (h₁ : Pieri E F d) (h₂ : Pieri F G e) (hf : Rational F)
    (hs : Pure E μ S) (hst : Stable F (copies (Index p q) S))
    (hmap : ∀ L, Intertwines F F L → Intertwines G G (L.compLeft (Index p q)))
    (hμ : Step d μ ν) (hν : Step e ν δ)
    (hunique : ∀ γ, Step d μ γ → Step e γ δ → γ = ν) :
    Nonempty (weightSpace E μ S ≃ₗ[ℂ]
      weightSpace G δ (copies (Index p q) (copies (Index p q) S))) := by
  rw [unique_intermediate h₁ h₂ hf hs hst hmap hunique]
  obtain ⟨e₁⟩ := (h₁ μ ν S hs).1 hμ
  obtain ⟨e₂⟩ := (h₂ ν δ _ (intermediate_pure _ hst)).1 hν
  exact ⟨(e₁.trans (LinearEquiv.ofEq _ _ intermediate_highest.symm)).trans e₂⟩

end Upq.Compact
