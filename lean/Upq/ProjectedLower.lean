import Upq.ProjectedSteps

/-! # Evaluation of the projected lower triangular product -/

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


theorem projected_lower (hl : L.Rational) (F : L.HeadMap M b) (hb : b = a+c)
    {x : (L.power d).V} (hx : x ∈ (L.power d).weight A.γ) :
    A.projected M u v a c d ((F.layer.expand d).f (A.falling L u (a+1) d x)) =
      (-1:ℂ)^d • F.layer.φ hm d x := by
  induction d generalizing L M with
  | zero =>
    subst b
    rw [pow_zero,one_smul]
    change M.travel A.γ (a+c) (passage u v a c) A.labels (F.f x) = F.f x
    generalize A.labels = w
    induction w with
    | nil => rfl
    | cons i w ih => rw [travel,Module.End.mul_apply,F.head_first ht.leading,ih]
  | succ d ih =>
    rw [falling_first,projected_down hm hg ht F hb
      (A.later_weight L u hl _ hx),L.rebase_later]
    rw [ih hm.defining hl.defining (F.derived hm) (L.rebase_weight hx),map_smul,
      F.derived_φ,pow_succ,mul_smul,neg_one_smul,LayerMap.φ_next]

end Order
end Upq.Angular
