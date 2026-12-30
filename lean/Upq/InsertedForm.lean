import Upq.SweepExcursion

/-! # The identity of forms for a first row of largest radius, equation (47) -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
open Space

theorem tail_operator (A : Order n) (x : Row) (M : Space (n+1)) (w : List (Crossing n)) :
    (A.prepend x 0).operator M (w.map Crossing.liftTail) = A.operator M.tailSpace w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [List.map_cons,operator,operator,prepend_γ,ih]
    simp only [Crossing.liftTail,exchange,raise,diff,front_old]

theorem excursion_H (A : Order n) (x : Row) (M : Space (n+1)) (v : M.V) :
    (A.prepend x 0).H M v = A.H M.tailSpace (A.excursion M x.u x.v v) := by
  rw [H,first_word,operator_append,first_operator,tail_operator]
  rfl

theorem inserted_form {D : Rows} (ha : A.Presents D) {x : Row}
    (hb : ∀ i, A.γ i ≤ x.γ) (hu : ∀ i, A.upperEnd i ≤ x.u)
    (hl : L.Rational) (hm : M.Rational) (F : L.HeadMap M b) (hf : b = x.γ+d)
    {v : (L.power d).V} (hv : v ∈ L.symWeight d A.γ) :
    ∃ y ∈ L.symWeight d A.γ,
      A.fused L (x.u+1:ℤ) 1 d y = A.fused L (x.v+1:ℤ) 1 d v ∧
      (A.prepend x 0).H M (F.layer.φ hm d v) =
        A.H M.tailSpace (F.layer.φ hm d y) := by
  obtain ⟨y,hy,h₁,h₂⟩ := double_passage ha (c := x.v) hb hu hl hm F
    (by rw [hf,Row.γ,add_assoc]) hv
  exact ⟨y,hy,by push_cast; exact h₁,by rw [excursion_H,h₂]⟩

end Order
end Upq.Angular
