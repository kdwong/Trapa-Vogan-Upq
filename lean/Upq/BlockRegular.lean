import Upq.BlockComparison

/-! # The reduced equation is regular for every positive translation -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {H K P : Module.End ℂ V} {S : Submodule ℂ V} {a c s : ℝ}
variable {T : Submodule ℂ W} {B Q : Module.End ℂ W} {F : V →ₗ[ℂ] W}

namespace BlockComparison
variable (h : BlockComparison S T H K P B Q F a c)
    (hH : ∀ x ∈ S, ∀ y ∈ S, ⟪H x,y⟫_ℂ = ⟪x,H y⟫_ℂ)
    (hP : ∀ x ∈ S, ∀ y ∈ S, ⟪H (P x),y⟫_ℂ = ⟪x,H (P y)⟫_ℂ)
    (hK : ∀ x ∈ S, ∀ y ∈ S, ⟪H (K x),y⟫_ℂ = ⟪x,H (K y)⟫_ℂ)

include hH hP hK in
theorem eliminated_symmetric (a c s : ℝ) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    ⟪H (eliminated P K a c s x),y⟫_ℂ = ⟪x,H (eliminated P K a c s y)⟫_ℂ := by
  simp only [eliminated_apply,map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,map_mul,Complex.conj_ofReal,hH _ hx _ hy,hP _ hx _ hy,hK _ hx _ hy]

include h in
theorem eliminated_stable (s : ℝ) {x : V} (hx : x ∈ S) :
    H (eliminated P K a c s x) ∈ S :=
  h.stableH _ (S.add_mem (S.smul_mem _ (S.add_mem (h.stableP x hx) (S.smul_mem _ hx)))
    (S.smul_mem _ (h.stableK x hx)))

include h hH hP hK in
theorem eliminated_regular [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (hs : 0 < s)
    (hj : ∀ x ∈ S, H (K x) = 0 → H (P x + (s:ℂ) • x) = 0 → H x = 0)
    (hw : ∀ w ∈ T, B (Q w + (s:ℂ) • w) = 0 → B w = 0)
    {x : V} (hx : x ∈ S) (hz : H (eliminated P K a c s x) = 0) : H x = 0 := by
  apply eliminated_kernel h.posA h.posC hs hj hx _ hz
  have hk := h.stableH _ (h.stableK x hx)
  obtain ⟨q,hq,he⟩ := h.solve hs hj hw _ hk
  have hh : ⟪x,H (eliminated P K a c s q)⟫_ℂ = 0 := by
    rw [← eliminated_symmetric hH hP hK a c s hx hq,hz,inner_zero_left]
  rw [he,inner_smul_right,← hK _ hx _ hk] at hh
  have hn : -((a:ℂ)*c+s+c) ≠ 0 := by
    have := h.posA
    have := h.posC
    exact_mod_cast (show -(a*c+s+c) ≠ 0 from neg_ne_zero.mpr (by positivity))
  exact inner_self_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hn)

end BlockComparison
end Upq.Hermitian
