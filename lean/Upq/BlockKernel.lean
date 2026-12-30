import Upq.TwoBlocks
import Mathlib.Tactic.Positivity

/-! # The common kernel for a negative spectral value in (70) -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {H K P : Module.End ℂ V} {S : Submodule ℂ V} {a c s : ℝ}

theorem blocks_kernel (ha : 0 < a) (hc : 0 < c) (hs : 0 < s)
    (hK : ∀ x, H (K x) = K (H x))
    (hj : ∀ x ∈ S, H (K x) = 0 → H (P x + (s:ℂ) • x) = 0 → H x = 0)
    {p q : V} (hq : q ∈ S) (he : H (K p) = H (K q))
    (hz : H.prodMap H (blocks P K a c (p,q) + (s:ℂ) • (p,q)) = 0) :
    H.prodMap H (p,q) = 0 := by
  have h₁ : H ((a:ℂ) • ((c:ℂ) • p + q) + (s:ℂ) • p) = 0 := congrArg Prod.fst hz
  have h₂ : H (K ((c:ℂ) • p + q) + P q + (s:ℂ) • q) = 0 := congrArg Prod.snd hz
  have hk : H (K q) = 0 := by
    have hn : (a:ℂ)*(c+1)+s ≠ 0 := by
      exact_mod_cast (show a*(c+1)+s ≠ 0 by positivity)
    refine Or.resolve_left ((smul_eq_zero (r := (a:ℂ)*(c+1)+s)).mp ?_) hn
    have e := congrArg K h₁
    simp only [map_add,map_smul,← hK,he,map_zero] at e
    rw [← e]
    module
  have hu : H q = 0 := by
    apply hj q hq hk
    rw [add_assoc,map_add,map_add,map_smul,map_add,map_smul,he,hk,smul_zero,zero_add,
      zero_add] at h₂
    exact h₂
  have hv : H p = 0 := by
    have hn : (a:ℂ)*c+s ≠ 0 := by exact_mod_cast (show a*c+s ≠ 0 by positivity)
    rw [map_add,map_smul,map_smul,map_add,map_smul,hu,add_zero,smul_smul,← add_smul] at h₁
    exact (smul_eq_zero.mp h₁).resolve_left hn
  exact Prod.ext hv hu

theorem eliminated_kernel (ha : 0 < a) (hc : 0 < c) (hs : 0 < s)
    (hj : ∀ x ∈ S, H (K x) = 0 → H (P x + (s:ℂ) • x) = 0 → H x = 0)
    {q : V} (hq : q ∈ S) (hk : H (K q) = 0) (hz : H (eliminated P K a c s q) = 0) :
    H q = 0 := by
  have hn : (a:ℂ)*c+s ≠ 0 := by exact_mod_cast (show a*c+s ≠ 0 by positivity)
  rw [eliminated_apply,map_add,map_smul,map_smul,hk,smul_zero,add_zero] at hz
  exact hj q hq hk ((smul_eq_zero.mp hz).resolve_left hn)

end Upq.Hermitian
