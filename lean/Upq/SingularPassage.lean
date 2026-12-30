import Upq.FusedReverse
import Upq.SingularCut

/-! # The vanishing assertion in (45), before passage to the simple quotient -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
open Space
variable {D : Rows}

variable {w l : List (Fin n)}
def returning (A : Order n) (M : Space (n+1)) (a c : ℤ) (l : List (Fin n)) :=
  M.travel A.γ (a+c) (passage A.upperEnd A.lowerEnd a c) l.reverse *
    M.travel A.γ (a+c) (passage A.lowerEnd A.upperEnd a c) A.labels *
    A.H M.tailSpace

theorem singular_passage (ha : A.Presents D)
    (hc : A.SplitAt A.upperEnd A.lowerEnd a c w l) (hca : c ≤ a)
    (hl : L.Rational) (hm : M.Rational) (F : L.HeadMap M b) (hf : b = a+(c+d))
    (hp : Opposition.positive D) (hq : Opposition.polynomial D (c+1))
    {x : (L.power d).V} (hx : x ∈ L.symWeight d A.γ)
    (h₀ : A.H (L.power d) (A.fused L (c+1:ℤ) 1 d x) = 0) :
    A.returning M a c l (F.layer.φ hm d x) = 0 := by
  have hg : A.lowerEnd + A.upperEnd = A.γ := (add_comm _ _).trans hc.sum
  have hv : ∀ i, A.lowerEnd i ≤ a := by
    intro i
    have h := hc.leading i
    rw [← hc.sum,Pi.add_apply] at h
    have : A.lowerEnd i ≤ A.upperEnd i := (A.row i).valid
    omega
  have he : A.LinearExchange A.lowerEnd := reverse_upper ha
  have he' : A.reverse.LinearExchange A.upperEnd := LinearExchange.reverse (lower_exchange ha)
  obtain ⟨y,hy,hy₁,hy₂⟩ := passage_formula hg hc.leading hv he he' hl hm F hf (sym_H hl hx)
  have hz := reversed_zero hl ha hp hq hx h₀
  rw [Int.cast_add,Int.cast_one,← hy₁,he.commute hl hy.1 hy.2] at hz
  have hn : A.rising L A.lowerEnd (c+1) d y = 0 :=
    A.rising_injective L d (z := a+1) (u := A.lowerEnd)
      (fun i ↦ (show (A.lowerEnd i:ℝ) ≤ a by exact_mod_cast hv i).trans_lt (by linarith)) (hz.trans (map_zero _).symm)
  rw [returning,Module.End.mul_apply,Module.End.mul_apply,
    opposition_map (hl.power d) hm.tailSpace _ (F.layer.φ_old hm d),hy₂,map_smul,
    ← hc.second hl hm F hf hy,hn,map_zero,smul_zero]

end Order
end Upq.Angular
