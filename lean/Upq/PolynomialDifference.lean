import Upq.TensorCasimir
import Upq.TriangleWeights

/-! # Polarization of the monic quadratic in the spectral parameter -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}

namespace Space

def slope (L : Space n) (c : ℝ) : Module.End ℂ L.Bundle :=
  ((c : ℂ) - 1) • (1 : Module.End ℂ L.Bundle) - Order.omegaF L

theorem slope_apply (L : Space n) (c : ℝ) (x : L.Bundle) :
    L.slope c x = ((c : ℂ) - 1) • x - Order.omegaF L x := rfl

theorem Embedding.slope {M : Space n} (e : M.Embedding L.defining) (hl : L.Simple δ)
    {k : Fin n} (hm : M.Simple (δ+box k)) (c : ℝ) (v : M.V) :
    L.slope c (e.f v) = ((c-1-(δ k : ℝ)+k.val : ℝ) : ℂ) • e.f v := by
  rw [slope_apply,e.tensor_eigenvalue hl hm]
  push_cast
  module

end Space
namespace Order

theorem expand_P (L : Space n) (A : Order n) (z : ℝ) (x : L.Bundle) :
    A.P L z x = ((z : ℂ)^2) • x - (z : ℂ) • (A.below L + A.above L) x +
      A.below L (A.above L x) := by
  simp only [P,U,T,Module.End.mul_apply,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.smul_apply,Module.End.one_apply,map_sub,map_smul]
  module

theorem difference (A : Order n) {x : L.Bundle} (hx : x ∈ L.defining.weight A.γ)
    (z t : ℝ) : A.P L z x - A.P L t x = ((z-t : ℝ) : ℂ) • L.slope (z+t) x := by
  rw [expand_P,expand_P,A.linear_coefficient L x hx,L.slope_apply]
  push_cast
  module

end Order
end Upq.Angular
