import Upq.ContractProduct
import Upq.FusionPositive

/-! # Mixed positivity for symmetric powers, in abstract form -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {d n : ℕ} {H : Module.End ℂ V}
namespace Fusion
variable {J : Fin (d+1) → Fin (d+1) → Module.End ℂ V}
    {B : Fin (d+1) → ℝ → Module.End ℂ V}
    {E : Fin (d+1) → Module.End ℂ V} {u : ℝ}
namespace Contractions
variable (c : Contractions n J B E)
include c


theorem inequality [FiniteDimensional ℂ V] (h : Fusion H J B) {K : Module.End ℂ V}
    {r : ℤ} (hr : 0 < r) (hk : K.IsPositive) (hs : ∀ i j, (K * J i j).IsSymmetric)
    (ha : ∀ i s, (K * attached E B r i s).IsSymmetric)
    (hp : ∀ i, (K * attached E B r i 0).IsPositive)
    {x : V} (hx : ∀ i j, i ≠ j → J i j x = x) :
    0 ≤ (⟪K (((r:ℂ)+d) • products B x - ∑ i, E i (products B x)),x⟫_ℂ).re := by
  have hn := (c.attach h r hk hs ha hp).nonnegative hx
  obtain ⟨s,h₀,he⟩ := c.evaluate (u := (r:ℝ)) (by exact_mod_cast hr) h
  rw [he x hx,map_smul,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,
    Complex.ofReal_intCast] at hn
  exact nonneg_of_mul_nonneg_right hn h₀

end Contractions
end Fusion
end Upq.Hermitian
