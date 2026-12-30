import Upq.PassageFormula
import Upq.RisingCommute
import Upq.FusedFactors

/-! # Composition of the two passages, equation (46) -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
open Space

def excursion (A : Order n) (M : Space (n+1)) (a c : ℤ) :=
  M.travel A.γ (a+c) (passage A.lowerEnd A.upperEnd a c) A.reverse.labels *
    M.travel A.γ (a+c) (passage A.upperEnd A.lowerEnd a c) A.labels

theorem double_passage {D : Rows} (ha : A.Presents D)
    (hb : ∀ i, A.γ i ≤ a+c) (hu : ∀ i, A.upperEnd i ≤ a)
    (hl : L.Rational) (hm : M.Rational) (F : L.HeadMap M b) (hf : b = a+(c+d))
    {x : (L.power d).V} (hx : x ∈ L.symWeight d A.γ) :
    ∃ y ∈ L.symWeight d A.γ, A.fused L (a+1) 1 d y = A.fused L (c+1) 1 d x ∧
      A.excursion M a c (F.layer.φ hm d x) = F.layer.φ hm d y := by
  have hg : A.upperEnd + A.lowerEnd = A.γ := rfl
  have hg' : A.lowerEnd + A.upperEnd = A.reverse.γ := (add_comm _ _).trans hg
  have hv : ∀ i, A.lowerEnd i ≤ a := fun i ↦ (A.row i).valid.trans (hu i)
  have he : A.LinearExchange A.upperEnd := lower_exchange ha
  have he' : A.reverse.LinearExchange A.lowerEnd := upper_exchange ha
  obtain ⟨p,hp,h₁,hr⟩ := passage_formula hg hb hu he he' hl hm F hf hx
  have he'' : A.reverse.reverse.LinearExchange A.upperEnd := by rw [reverse_reverse]; exact he
  obtain ⟨q,hq,h₂,hs⟩ := passage_formula hg' (a := a) (c := c) hb hv he' he'' hl hm F hf hp
  rw [reverse_reverse] at h₂
  rw [reverse_γ] at hs hq
  refine ⟨q,hq,?_,?_⟩
  · rw [fused_factors ha hl hq.1,fused_factors ha hl hx.1,h₂,
      he.commute hl hp.1 hp.2,h₁]
  · rw [excursion,Module.End.mul_apply,hr,map_smul,hs,smul_smul,← mul_pow,
      neg_mul_neg,one_mul,one_pow,one_smul]

end Order
end Upq.Angular
