import Upq.MonicPositive
import Upq.JointSolve

/-! # Positivity from surjectivity modulo a smaller radical -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

theorem positive_of_cover {H Q : Module.End ℂ V}
    (hp : H.IsPositive) (hq : Q.IsSymmetric) (hk : ker H ≤ ker Q)
    (hc : ∀ s : ℝ, 0 < s → ∀ x, ∃ y, Q y + (s:ℂ) • H y = H x) :
    Q.IsPositive := by
  let R : ℝ → Module.End ℂ V := fun t ↦ Q + (t:ℂ)^2 • H
  have hr (t : ℝ) : (R t).IsSymmetric := by
    intro x y
    simp only [R,LinearMap.add_apply,LinearMap.smul_apply,inner_add_left,inner_add_right,
      inner_smul_left,inner_smul_right,hq x y,hp.1 x y,map_pow,Complex.conj_ofReal]
  have he : R 0 = Q := by simp [R]
  rw [← he]
  apply monic_positive R hp hr
  · intro t x
    simp only [R,LinearMap.add_apply,LinearMap.smul_apply,Complex.ofReal_one,
      Complex.ofReal_zero]
    module
  · intro t x hx
    have h₁ : Q x = 0 := hk hx
    have h₂ : H x = 0 := hx
    simp [R,h₁,h₂]
  · intro t ht x hx
    obtain ⟨y,hy⟩ := hc (t^2) (sq_pos_of_pos ht) x
    rw [Complex.ofReal_pow] at hy
    change R t y = H x at hy
    apply null hp
    rw [← hy,hr t y x,show R t x = 0 from hx,inner_zero_right,Complex.zero_re]

theorem solve_modulo {S : Submodule ℂ V} {H J P : Module.End ℂ V}
    (h : ∀ x ∈ S, J x = 0 → H x = 0) (hs : ∀ x ∈ S, P x ∈ S)
    (hk : ∀ x ∈ S, J (P x) = 0 → J x = 0)
    {x : V} (hx : x ∈ S) : ∃ y ∈ S, H (P y) = H x := by
  obtain ⟨y,hy,he⟩ := solve_on_image hs hk hx
  refine ⟨y,hy,sub_eq_zero.mp ?_⟩
  rw [← map_sub]
  exact h _ (S.sub_mem (hs y hy) hx) (by rw [map_sub,he,sub_self])

end Upq.Hermitian
