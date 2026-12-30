import Upq.CutFamily

/-! # The radical implication of Proposition 8.4

For this application one needs only the vanishing assertion following
(45). The angular weight of the new row is maximal. Its radial position
is arbitrary, including a tie, and no Gram matrix is assumed invertible. -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
open Space
variable {D : Rows}
variable {x : Row} {k : Fin (n+1)}

theorem singular_zero (ha : A.Presents D) (hh : ∀ i, A.γ i ≤ x.γ)
    (hp : (A.prepend x k).Presents (x ::ₘ D))
    (hl : L.Rational) (hm : M.Rational) (F : L.HeadMap M b)
    (hf : b = x.γ + d) (hD : Opposition.positive D) (hP : Opposition.polynomial D (x.v+1))
    {y : (L.power d).V} (hy : y ∈ L.symWeight d A.γ)
    (h₀ : A.H (L.power d) (A.fused L (x.v+1:ℤ) 1 d y) = 0) :
    A.returning M x.u x.v (A.labelsFrom k) (F.layer.φ hm d y) = 0 :=
  singular_passage ha (presents_split hh hp) x.valid hl hm F
    (by rw [hf,Row.γ,add_assoc]) hD hP hy h₀

theorem singular_radical (ha : A.Presents D) (hh : ∀ i, A.γ i ≤ x.γ)
    (hp : (A.prepend x k).Presents (x ::ₘ D))
    (hl : L.Rational) (hm : M.Rational) (F : L.HeadMap M b)
    (hf : b = x.γ + d) (hD : Opposition.positive D) (hP : Opposition.polynomial D (x.v+1))
    {y : (L.power d).V} (hy : y ∈ L.symWeight d A.γ)
    (h₀ : A.H (L.power d) (A.fused L (x.v+1:ℤ) 1 d y) = 0)
    {v : M.V} (hv : v ∈ M.weight (A.prepend x k).γ)
    (he : A.approach x k M v = F.layer.φ hm d y) : (A.prepend x k).H M v = 0 := by
  apply (cutFamily ha hh hp).radical hp hm hv
  change A.throughCut x k M v = 0
  rw [throughCut,Module.End.mul_apply,he]
  exact singular_zero ha hh hp hl hm F hf hD hP hy h₀

end Order
end Upq.Angular
