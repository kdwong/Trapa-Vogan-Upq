import Upq.EliminationIdentity

/-! # Exact solvability in the first component, solvability modulo the radical in the second -/

noncomputable section
open LinearMap
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {S : Submodule ℂ V} {P : Submodule ℂ W}
  {B R U : Module.End ℂ V} {Y : W →ₗ[ℂ] V} {G C D : V →ₗ[ℂ] W}
  {h v s : ℝ}

theorem eliminate
    (hb : ∀ x ∈ S, 0 ≤ (⟪B x,x⟫_ℂ).re)
    (hn : ∀ x ∈ S, (⟪B x,x⟫_ℂ).re = 0 → B x = 0)
    (hu : ∀ x ∈ S, U (R x) ∈ S) (hy : ∀ p ∈ P, Y p ∈ S)
    (hg : ∀ x ∈ S, G x ∈ P)
    (h₁ : ∀ x ∈ S, 0 ≤ (⟪B (U (R x)),x⟫_ℂ).re)
    (h₂ : ∀ x ∈ S, 0 ≤ (⟪B (Y (G x)),x⟫_ℂ).re)
    (hc : ∀ x ∈ S, G x = (h:ℂ) • D x + C (R x))
    (he : ∀ x ∈ S, U (R x) = (h:ℂ) • R x - Y (C (R x)))
    (hh : 0 < h) (hv : 0 < v) (hs : 0 < s)
    {r : W} (hr : r ∈ P) {q : V} (hq : q ∈ S) :
    ∃ p ∈ P, ∃ y ∈ S, (h:ℂ) • ((v:ℂ) • p) + G y + (s:ℂ) • p = r ∧
      B ((v:ℂ) • Y p + Y (D y) + R y + (s:ℂ) • y - q) = 0 := by
  have ht : (↑(h*(h*v+s)):ℂ) • q - (↑(h*v):ℂ) • Y r ∈ S :=
    S.sub_mem (S.smul_mem _ hq) (S.smul_mem _ (hy _ hr))
  obtain ⟨y,hm,hz⟩ := two_estimates (R := U * R) (U := Y ∘ₗ G)
    hb hn hu (fun x hx ↦ hy _ (hg _ hx)) h₁ h₂
    (show 0 < h*v+s by positivity) hs (show 0 < h*(h*v+s)*s by positivity) ht
  obtain ⟨p,hp,heq⟩ := eliminate_column hh hv hs hr q y (hg y hm) (hc y hm) (he y hm) hz
  exact ⟨p,hp,y,hm,heq⟩

end Upq.Hermitian
