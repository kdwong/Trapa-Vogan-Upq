import Upq.ContractExchange
import Upq.PositionRegular

/-! # The polynomial family with a further dual defining factor -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {d n : ℕ} {H : Module.End ℂ V}
namespace Fusion
variable {J : Fin d → Fin d → Module.End ℂ V} {B : Fin d → ℝ → Module.End ℂ V}
    {E : Fin d → Module.End ℂ V} {i j k : Fin d} {u : ℝ}

def attached (E : Fin d → Module.End ℂ V) (B : Fin d → ℝ → Module.End ℂ V)
    (u : ℝ) (i : Fin d) (s : ℝ) := correction E i (u+s) * B i s

namespace Contractions
variable (c : Contractions n J B E)
include c

theorem pass (hij : i ≠ j) (r t : ℝ) (v : V) :
    B j t (correction E i r v) = correction E i r (B j t v) := by
  rw [correction_apply,correction_apply,map_sub,map_smul,c.apart i j hij]

theorem attach [FiniteDimensional ℂ V] (h : Fusion H J B) {K : Module.End ℂ V}
    (r : ℤ) (hk : K.IsPositive) (hs : ∀ i j, (K * J i j).IsSymmetric)
    (ha : ∀ i s, (K * attached E B r i s).IsSymmetric)
    (hp : ∀ i, (K * attached E B r i 0).IsPositive) :
    Fusion K J (attached E B r) where
  toPermutations := h.toPermutations
  metric := hk
  swapAdj := hs
  adj := ha
  positive := hp
  cont i := by
    simp only [attached,Module.End.mul_apply,correction_apply]
    exact ((Complex.continuous_ofReal.comp (continuous_const.add continuous_fst)).smul
      (h.cont i)).sub ((E i).continuous_of_finiteDimensional.comp (h.cont i))
  regular i k t ht := by
    have hn (b : ℤ) : (r:ℝ) + (t+k) ≠ b := by
      simpa using Angular.Order.lattice_gap r b ht (ε := 1) (Or.inl rfl) k
    exact (c.nonsingular (by simpa using hn 0) (by simpa using hn n) i).comp
      (h.regular i k t ht)
  action i j k s v := by
    simp only [attached,Module.End.mul_apply,correction_apply,map_sub,map_smul,c.change,h.action]
  exchange i j hij s t v := by
    simp only [attached,Module.End.mul_apply]
    rw [c.pass hij.symm,c.interchange h.toPermutations hij,h.exchange _ _ hij,c.pass hij]

end Contractions
end Fusion
end Upq.Hermitian
