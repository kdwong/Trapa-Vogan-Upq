import Upq.PeelProduct
import Upq.OneMore

/-! # Moving the extra defining factor through the shorter product -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space Hermitian
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}
    {A : Order n} {D : Rows} {x : Row}

namespace Order

theorem shorter_val (hl : L.Rational) (a : ℤ) (w : (L.power (d+1)).weight A.γ) :
    (Fusion.laterProduct (A.family hl a 1) w).val = A.shorter L a d w.val := by
  rw [Fusion.laterProduct,Fusion.products,shorter]
  apply map_prod_apply Subtype.val
  intro i y
  rw [family_val,one_mul]

end Order
end Upq.Angular
