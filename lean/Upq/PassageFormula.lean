import Upq.SymmetricWeight
import Upq.ProjectedRising

/-! # The single passage formula on symmetric tensors, equation (46) -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
open Space

theorem admissible_passage (hg : u+v = A.γ) (hb : ∀ i, A.γ i ≤ a+c) (hu : ∀ i, u i ≤ a) :
    AdmissibleTravel A.γ (a+c) (passage u v a c) := by
  refine ⟨hb,?_⟩
  intro i
  have hi : (u i:ℝ) ≤ a := by exact_mod_cast hu i
  rw [← hg,Pi.add_apply,passage,orientationRadius]
  push_cast
  linarith

theorem passage_formula (hg : u+v = A.γ) (hb : ∀ i, A.γ i ≤ a+c) (hu : ∀ i, u i ≤ a)
    (he : A.LinearExchange u) (he' : A.reverse.LinearExchange v)
    (hl : L.Rational) (hm : M.Rational) (F : L.HeadMap M b) (hf : b = a+(c+d))
    {x : (L.power d).V} (hx : x ∈ L.symWeight d A.γ) :
    ∃ y ∈ L.symWeight d A.γ,
      A.rising L u (a+1) d y = A.reverse.rising L v (c+1) d x ∧
      M.travel A.γ (a+c) (passage u v a c) A.labels (F.layer.φ hm d x) =
        (-1:ℂ)^d • F.layer.φ hm d y := by
  have ht := admissible_passage hg hb hu
  have hz (i) : (u i:ℝ) < a+1 := by
    have h : (u i:ℝ) ≤ a := by exact_mod_cast hu i
    linarith
  obtain ⟨y,hy,e⟩ := he.preimage hl hz (he'.sym_mem hl hx (c+1))
  refine ⟨y,hy,e,?_⟩
  rw [← projected_V hm hg ht hl F hf hx.1 hx.2,← e,projected_U hm hg ht hl F hf hy.1 hy.2]

end Order
end Upq.Angular
