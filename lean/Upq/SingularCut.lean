import Upq.RegularCut

/-! # The two passage identities at a singular radial position -/

noncomputable section
open Filter LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Upq.Specialization
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
variable {w : List (Fin n)} {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
open Space
variable {l : List (Fin n)}
namespace SplitAt
variable (h : A.SplitAt u v a c w l)

include h

theorem regular_prefix (M : Space (n+1)) (x : M.V) :
    Upq.Specialization.Regular
      (fun p ↦ M.travel A.γ (a+c) (fun i ↦ -(passage u v a c i + p)) w x)
      (M.travel A.γ (a+c) (-passage u v a c) w x) := by
  refine regular_travel (s := fun p i ↦ -(passage u v a c i + p)) ?_
    (Upq.Specialization.Regular.const x) w ?_
  · intro i
    simp only [Pi.neg_apply,Complex.ofReal_neg,Complex.ofReal_add,Complex.ofReal_natCast]
    simpa only [zero_sub,add_zero] using
      (Scalar.const 0).sub ((Scalar.const (passage u v a c i:ℂ)).add Scalar.param)
  · intro i hi
    simpa using denominator_pos (diff (frontWeight A.γ (a+c)) 0 i.succ) 0
      (neg_nonneg.mpr (h.prior i hi))

variable (hl : L.Rational) (hm : M.Rational) (F : L.HeadMap M b)
    (hb : b = a+(c+d)) {x : (L.power d).V} (hx : x ∈ L.symWeight d A.γ)
include hl hm hb hx

theorem first :
    specialized A M u v a c w F d (A.reverse.rising L u (a+1) d x) =
      (-1:ℂ)^d • M.travel A.γ (a+c) (-passage u v a c) w (F.layer.φ hm d x) := by
  have he := A.reverse.specialize_lines hl (affine_upper u w) (fun i : Fin d ↦ (a:ℝ)+1+i.val)
    (h.specialize hl hm F hb) x hx.1
  simp only [comp_apply,displace_zero,sub_zero] at he
  refine he.unique ((Upq.Specialization.Regular.smul (Scalar.const ((-1:ℂ)^d))
    (h.regular_prefix M (F.layer.φ hm d x))).congr ?_)
  filter_upwards [h.admissible] with p ht
  rw [varied,← rising,cut_upper hm (sum_displace h.sum _) (ht 0) hl F hb hx.1 w hx.2,
    prefix_travel]

theorem second :
    specialized A M u v a c w F d (A.rising L v (c+1) d x) =
      M.travel A.γ (a+c) (passage u v a c) l.reverse (F.layer.φ hm d x) := by
  have he := A.specialize_lines hl (affine_lower v w) (fun i : Fin d ↦ (c:ℝ)+1+i.val)
    (h.specialize hl hm F hb) x hx.1
  simp only [comp_apply,displace_zero,add_zero] at he
  refine he.unique ((Upq.Specialization.Regular.const _).congr ?_)
  filter_upwards [h.admissible,cancellation hm A.γ u v a c w] with p ht hc
  rw [varied,← rising,cut_lower_sym hm (sum_displace h.sum _) (ht 0) hl F hb hx.1
    h.labels (hc 0) hx.2,tail_travel _ _ _ _ _ _ _ h.labels]
  simp

end SplitAt
end Order
end Upq.Angular
