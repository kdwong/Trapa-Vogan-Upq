import Upq.LastLift

/-! # Intertwining the enlarged dual polynomial -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Order
variable (ha : A.Presents D) (hl : L.Rational) (hp : Opposition.positive D)
    (ht : Opposition.polynomial D (x.v+1))
    (hm : M.Rational) (F : L.HeadMap M b)
    (hh : 0 < (n:ℤ)+a+x.v) (hf : b = x.γ + ↑(d+1:ℕ))
    {r : (L.power d).V} {q : (L.carried (d+1)).V}

include ha hl hp ht hh hf

theorem last_intertwining (hr : r ∈ L.symWeight d A.γ)
    (hw : q ∈ L.contragredient.symWeight (d+1) A.γ) :
    (A.prepend x 0).Q M a (F.lastLift hm d r q) =
    F.lastLift hm d (A.firstColumn L x a d r q) (A.secondColumn L x a b d r q) := by
  have he := A.dual_blocks M x a (F.lastLift hm d r q)
  dsimp only at he
  rw [Complex.ofReal_intCast,F.lastLift_raised hm r hw.2] at he
  refine M.separate 0 ?_ ?_
  · rw [he.1,F.lastLift_new hm _ (secondColumn_mem ha hl hp ht hh hf hr hw).2,
      column_difference hl hf hw,map_smul]
  · rw [he.2,F.lastLift_old hm,F.lastLift_old hm,F.oldLift_Q hm,secondColumn]
    simp only [map_add,map_smul]
    rw [F.oldLift_lower hm,F.oldLift_lower hm]

end Order
end Upq.Angular
