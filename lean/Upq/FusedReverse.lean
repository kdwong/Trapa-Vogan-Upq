import Upq.ReverseLines
import Upq.DoublePassage

/-! # The reversed product represents the compact adjoint on the symmetric power -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
open Space
variable {D : Rows}

variable (hl : L.Rational) {x y : (L.power d).V}
include hl

theorem rising_adjoint (A : Order n) (u : Weight n) (z : ℝ)
    (hx : L.Signed (d := d) 1 x) (hy : L.Signed (d := d) 1 y) :
    ⟪A.rising L u z d x,y⟫_ℂ = ⟪x,A.reverse.rising L u z d y⟫_ℂ := by
  cases d with
  | zero => rfl
  | succ d =>
    rw [rising,lines,List.ofFn_eq_map]
    exact (A.sublines_adjoint hl u (fun i ↦ z+i.val) (List.finRange _) x y).trans
      (A.reverse.reversed_inner _ _ hx hy)

theorem fused_reverse (ha : A.Presents D) (hx : x ∈ L.symWeight d A.γ)
    (hy : y ∈ L.symWeight d A.γ) (z : ℝ) :
    ⟪A.fused L z 1 d x,y⟫_ℂ = ⟪x,A.rising L A.lowerEnd z d
      (A.reverse.rising L A.upperEnd z d y)⟫_ℂ := by
  have he : A.reverse.LinearExchange A.upperEnd := LinearExchange.reverse (lower_exchange ha)
  rw [fused_factors ha hl hx.1,
    rising_adjoint hl _ _ _ (LinearExchange.sym_mem (upper_exchange ha) hl hx z).2 hy.2,
    rising_adjoint hl _ _ _ hx.2 (he.sym_mem hl hy z).2,reverse_reverse]

theorem reversed_zero (ha : A.Presents D) (hp : Opposition.positive D)
    (hb : Opposition.polynomial D a) (hx : x ∈ L.symWeight d A.γ)
    (h₀ : A.H (L.power d) (A.fused L a 1 d x) = 0) :
    A.rising L A.lowerEnd a d
      (A.reverse.rising L A.upperEnd a d (A.H (L.power d) x)) = 0 := by
  have hu : A.reverse.LinearExchange A.upperEnd := LinearExchange.reverse (lower_exchange ha)
  have hv : A.LinearExchange A.lowerEnd := reverse_upper ha
  have hy := hv.sym_mem hl (hu.sym_mem hl (sym_H (A := A) hl hx) a) a
  have e := fused_hermitian ha hl hp hb (Or.inl rfl) hy.1 hx.1 hy.2 hx.2
  rw [h₀,inner_zero_right,hermitian ha (hl.power d) (A.fused_weight hl hy.1 a 1) hx.1,
    fused_reverse hl ha hy (sym_H (A := A) hl hx)] at e
  exact inner_self_eq_zero.mp e

end Order
end Upq.Angular
