import Upq.TwoEstimates

/-! # Elimination in the two-component system of Section 14 -/

noncomputable section
open LinearMap
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {S : Submodule ℂ V} {P : Submodule ℂ W}
  {B R U : Module.End ℂ V} {Y : W →ₗ[ℂ] V} {G C D : V →ₗ[ℂ] W}
  {h v s : ℝ}

omit [FiniteDimensional ℂ V]

theorem second_equation (r p : W) (q y : V)
    (hg : G y = (h:ℂ) • D y + C (R y))
    (hu : U (R y) = (h:ℂ) • R y - Y (C (R y)))
    (hp : (↑(h*v+s):ℂ) • p + G y = r) :
    ((↑(h*v+s):ℂ) • U (R y) + (s:ℂ) • Y (G y) + (↑(h*(h*v+s)*s):ℂ) • y) -
      ((↑(h*(h*v+s)):ℂ) • q - (↑(h*v):ℂ) • Y r) =
      (↑(h*(h*v+s)):ℂ) • ((v:ℂ) • Y p + Y (D y) + R y + (s:ℂ) • y - q) := by
  rw [← hp,hu,hg]
  simp only [map_add,map_smul,Complex.ofReal_add,Complex.ofReal_mul]
  module

theorem eliminate_column (hh : 0 < h) (hv : 0 < v) (hs : 0 < s)
    {r : W} (hr : r ∈ P) (q y : V) (hy : G y ∈ P)
    (hg : G y = (h:ℂ) • D y + C (R y))
    (hu : U (R y) = (h:ℂ) • R y - Y (C (R y)))
    (he : B ((↑(h*v+s):ℂ) • U (R y) + (s:ℂ) • Y (G y) + (↑(h*(h*v+s)*s):ℂ) • y) =
      B ((↑(h*(h*v+s)):ℂ) • q - (↑(h*v):ℂ) • Y r)) :
    ∃ p ∈ P, (h:ℂ) • ((v:ℂ) • p) + G y + (s:ℂ) • p = r ∧
      B ((v:ℂ) • Y p + Y (D y) + R y + (s:ℂ) • y - q) = 0 := by
  let p := (↑(h*v+s):ℂ)⁻¹ • (r-G y)
  have hn : (↑(h*v+s):ℂ) ≠ 0 := by exact_mod_cast (show h*v+s ≠ 0 by positivity)
  have hp : (↑(h*v+s):ℂ) • p + G y = r := by
    unfold p
    rw [smul_inv_smul₀ hn,sub_add_cancel]
  refine ⟨p,P.smul_mem _ (P.sub_mem hr hy),?_,?_⟩
  · rw [Complex.ofReal_add,Complex.ofReal_mul,add_smul,mul_smul] at hp
    rw [add_right_comm,hp]
  · rw [← sub_eq_zero,← map_sub,second_equation r p q y hg hu hp,map_smul] at he
    exact (smul_eq_zero.mp he).resolve_left (by
      exact_mod_cast (show h*(h*v+s) ≠ 0 by positivity))

end Upq.Hermitian
