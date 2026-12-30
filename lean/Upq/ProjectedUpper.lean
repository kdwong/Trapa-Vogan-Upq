import Upq.ProjectedLower

/-! # Evaluation of the projected upper triangular product -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
open Space
variable (hm : M.Rational) (hg : u+v = A.γ)
    (ht : AdmissibleTravel A.γ (a+c) (passage u v a c))
include hm hg ht


theorem projected_higher (hl : L.Rational) (F : L.LayerMap M b) (hb : b = a+(c+d))
    {x : (L.power d).V} (hx : x ∈ (L.power d).weight A.γ) :
    A.projected M u v a (c+d) d ((F.expand d).f (A.reverse.falling L v (c+1) d x)) =
      M.travel A.γ (a+c) (passage u v a c) A.labels (F.φ hm d x) := by
  induction d generalizing L b with
  | zero =>
    rw [Nat.cast_zero,add_zero]
    rfl
  | succ d ih =>
    have ht' : AdmissibleTravel A.γ (a+(c+d)) (passage u v a (c+d)) := by
      rw [passage_add,← add_assoc]
      exact ht.add d
    have hz : (c:ℝ)+1+d = ((c+d+1:ℤ):ℝ) := by push_cast; ring
    rw [falling_first,reverse_down,hz,Nat.cast_succ,← add_assoc,
      projected_upper hm hg ht' F (by omega) (A.reverse.later_weight L v hl _ hx),
      L.rebase_later,LayerMap.φ_next]
    exact ih hl.defining (F.lowered hm) (by omega) (L.rebase_weight hx)

end Order
end Upq.Angular
