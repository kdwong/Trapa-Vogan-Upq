import Upq.VolumeTriangle
import Upq.FusedFactors
import Upq.Cofactor

/-! # The determinant identity on the top exterior power -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {L : Space (n+1)} {u v : Weight (n+1)} {A : Order (n+1)}
namespace Order
variable {D : Rows} {i j : Fin (n+1)} {x : (L.power (n+1)).V}

theorem fused_volume (ha : A.Presents D) (hl : L.Rational) (z : ℝ)
    (hx : x ∈ (L.power (n+1)).weight A.γ) (hs : L.Signed (d := n+1) (-1) x) :
    A.fused L z (-1) (n+1) x = (A.delta z:ℂ) • x := by
  have hf := factors_list ha hl (List.nodup_finRange (n+1)) hx (fun i ↦ z-i.val)
  rw [fused,List.ofFn_eq_map]
  simp only [neg_one_mul,← sub_eq_add_neg]
  rw [hf]
  have he := LinearExchange.volume (upper_exchange ha) hl hx hs z
  have hg := LinearExchange.volume (lower_exchange ha) hl hx hs z
  simp only [lines,List.ofFn_eq_map] at he hg
  unfold sublines
  rw [he,map_smul,hg,smul_smul,delta,prod_mul_distrib,mul_comm]
  push_cast
  rfl

end Order
end Upq.Angular
