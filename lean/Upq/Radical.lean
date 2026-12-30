import Upq.SimpleQuotient

/-! # The kernel is orthogonal to the generating line and its translates -/

noncomputable section
open ClassicalFPP Finset
namespace Upq.UnitaryPair
open Upq.Compact

variable {p q : ℕ} {G : UnitaryPair p q} {T : Representations.{0} G.pair} {μ : Dominant p q}
  (Y : G.SimpleQuotient T) (hc : T.IsHarishChandra)

theorem SimpleQuotient.no_component (hμ : G.Occurs Y.Y μ)
    (hl : Module.finrank ℂ (G.hw T μ) = 1) {x : T.V} (hx : x ∈ LinearMap.ker Y.map) :
    (G.resolution T hc).proj μ x = 0 := by
  let E := G.units T
  let N := LinearMap.ker Y.map
  have hn : Stable E N := fun _ _ _ y hy ↦ Y.ker_stable _ y hy
  have hb : N ⊓ isotype E μ = ⊥ := by
    by_contra h
    have hs : Stable E (N ⊓ isotype E μ) :=
      fun i j hij y hy ↦ ⟨hn i j hij y hy.1, isotype_stable E μ i j hij y hy.2⟩
    obtain ⟨v,hv,hw,hne⟩ := (G.resolution T hc).highest_in μ _ hs inf_le_right h
    exact Y.survives hμ hl hw hne hv.1
  have he : (G.resolution T hc).proj μ x ∈ N ⊓ isotype E μ :=
    ⟨(G.resolution T hc).natural μ N hn x hx,(G.resolution T hc).mem μ x⟩
  rwa [hb, Submodule.mem_bot] at he

include hc in
theorem SimpleQuotient.orthogonal_line (H : G.Form T) (hμ : G.Occurs Y.Y μ)
    (hl : Module.finrank ℂ (G.hw T μ) = 1)
    {v x : T.V} (hv : v ∈ G.hw T μ) (hx : Y.map x = 0) : H.toForm v x = 0 := by
  obtain ⟨s,hs⟩ := (G.resolution T hc).expansion x
  have he : H.toForm v (∑ ν ∈ s, (G.resolution T hc).proj ν x) = 0 := by
    rw [map_sum]
    apply sum_eq_zero
    intro ν _
    by_cases h : μ = ν
    · subst ν
      rw [Y.no_component hc hμ hl hx, map_zero]
    · exact G.orthogonal T hc H h (highest_le _ _ hv) ((G.resolution T hc).mem ν x)
  rwa [hs s (by rfl)] at he

abbrev leftOrthogonal (H : G.Form T) (N : Submodule ℂ T.V) : Submodule ℂ T.V :=
  N.orthogonalBilin H.toForm.flip

theorem stable_orthogonal (H : G.Form T) {N : Submodule ℂ T.V} (h : G.StableLie T N) :
    G.StableLie T (leftOrthogonal H N) := by
  intro Z v hv x hx
  rw [LinearMap.flip_apply,H.lieInvariant]
  exact hv _ (N.neg_mem (h _ x hx))

include hc in
theorem SimpleQuotient.kernel_in_radical (H : G.Form T)
    (hs : ∀ Z : G.SimpleQuotient T, G.Occurs Z.Y μ)
    (hl : Module.finrank ℂ (G.hw T μ) = 1) : ∀ z x, Y.map x = 0 → H.toForm z x = 0 := by
  obtain ⟨v,hv,h0⟩ := (G.occurs_iff_highest T hc μ).mp (Y.occurs hc (hs Y))
  have hv' : v ∈ leftOrthogonal H (LinearMap.ker Y.map) :=
    fun _ hx ↦ Y.orthogonal_line hc H (hs Y) hl hv hx
  have ht := generated_by_line hc hs hl hv h0 (stable_orthogonal H Y.ker_stable) hv'
  exact fun z x hx ↦ (show z ∈ leftOrthogonal H (LinearMap.ker Y.map) from
    Submodule.eq_top_iff'.mp ht z) x hx

end Upq.UnitaryPair
