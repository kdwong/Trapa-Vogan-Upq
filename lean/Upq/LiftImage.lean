import Upq.HeadPair
import Upq.WeightPreimage

/-! # The image of K after adjoining the first row -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {b : ℤ}
namespace HeadFace
variable (F : HeadFace L M b)
variable {δ γ : Weight n}

theorem K_pair (hm : M.Rational) (p q : L.Bundle) :
    M.K b (F.pair p q) = F.lift (p-q) := by
  rw [M.K_apply,F.lift_apply]
  apply M.bundle_ext
  intro i
  rw [map_sub,map_smul,Order.casimir_apply,Fin.sum_univ_succ]
  induction i using Fin.cases with
  | zero =>
    simp only [F.pair_zero,F.pair_succ,F.first_lower hm,map_sub]
    rw [← F.lower_apply q]
    module
  | succ i =>
    simp only [F.pair_zero,F.pair_succ,F.cross_lower hm,F.old,← map_sum,map_sub,map_neg]
    rw [L.K_apply b q,map_sub,map_smul,Order.casimir_apply,map_sub,map_smul]
    abel

theorem K_image (hl : L.Simple δ) (hm : M.Simple (frontWeight δ b))
    {v : M.Bundle} (hv : v ∈ M.defining.weight (frontWeight γ b)) :
    ∃ x ∈ L.defining.weight γ, F.lift x = M.K b v := by
  obtain ⟨p,hp,q,hq,rfl⟩ := F.pair_surjective hl hm hv
  exact ⟨p-q,Submodule.sub_mem _ hp hq,(F.K_pair hm.rational p q).symm⟩

end HeadFace
end Upq.Angular.Space
