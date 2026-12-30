import Upq.PositiveCover

/-! # Comparing a form on a weight space by a second null space -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {W S : Submodule ℂ V} {H P : Module.End ℂ V}

theorem weight_cover (hw : ∀ x ∈ W, H x ∈ W) (hp : ∀ x ∈ W, P x ∈ W)
    (hh : ∀ x ∈ W, ∀ y ∈ W, ⟪H x,y⟫_ℂ = ⟪x,H y⟫_ℂ)
    (hn : ∀ x ∈ W, 0 ≤ (⟪H x,x⟫_ℂ).re)
    (he : ∀ x ∈ W, ∀ y ∈ W, ⟪H (P x),y⟫_ℂ = ⟪x,H (P y)⟫_ℂ)
    (h₀ : ∀ x ∈ W, H x = 0 → H (P x) = 0)
    (hs : S ≤ W) (hi : ∀ x ∈ S, P x ∈ S)
    (hg : ∀ x ∈ W, ∃ y ∈ S, H y = H x) (J : Module.End ℂ V)
    (hj : ∀ x ∈ S, J x = 0 → H x = 0)
    (hk : ∀ s : ℝ, 0 < s → ∀ x ∈ S, J (P x + (s:ℂ) • x) = 0 → J x = 0) :
    ∀ x ∈ W, 0 ≤ (⟪H (P x),x⟫_ℂ).re := by
  let U := H.restrict hw
  let T := P.restrict hp
  have hu : U.IsPositive :=
    ⟨fun x y ↦ hh x x.property y y.property,fun x ↦ hn x x.property⟩
  suffices h : (U*T).IsPositive from fun x hx ↦ h.2 ⟨x,hx⟩
  apply positive_of_cover hu (fun x y ↦ he x x.property y y.property)
  · intro x hx
    exact Subtype.ext (h₀ x x.property (congrArg Subtype.val hx))
  intro s hpos x
  obtain ⟨v,hv,hv'⟩ := hg x x.property
  let F := P + (s:ℂ) • 1
  have hf (y) (hy : y ∈ S) : F y ∈ S := S.add_mem (hi y hy) (S.smul_mem _ hy)
  obtain ⟨u,hu,he⟩ := solve_modulo hj hf (hk s hpos) hv
  refine ⟨⟨u,hs hu⟩,Subtype.ext ?_⟩
  change H (P u) + (s:ℂ) • H u = H x.val
  rw [← map_smul,← map_add]
  exact he.trans hv'

end Upq.Hermitian
