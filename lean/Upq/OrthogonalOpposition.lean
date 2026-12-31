import Upq.CompactPieri
import Upq.TypeSplitting
import Upq.HighestExchange

/-! # The opposition form respects orthogonal decompositions -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n : ℕ} {L M : Space n} {γ δ : Weight n}

namespace Embedding
variable (e : L.Embedding M)

theorem injective : Function.Injective e.f := by
  intro x y h
  apply ext_inner_right ℂ
  intro z
  rw [← e.isometry,← e.isometry y,h]

theorem weight {x : L.V} (hx : x ∈ L.weight γ) : e.f x ∈ M.weight γ := by
  intro i
  rw [e.equiv,hx,map_smul]

theorem exchange (hl : L.Rational) (hm : M.Rational) (i j : Fin n)
    (t : ℝ) (x : L.V) :
    M.exchange γ i j t (e.f x) = e.f (L.exchange γ i j t x) := by
  unfold Space.exchange
  apply Hermitian.spectral_map
  intro v
  unfold Space.raise
  split <;> simp only [hl.adjoint,hm.adjoint,Module.End.mul_apply,e.equiv]

theorem opposition (hl : L.Rational) (hm : M.Rational) (A : Order n) (x : L.V) :
    A.H M (e.f x) = e.f (A.H L x) := by
  unfold Order.H
  generalize A.word = w
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    rw [Order.operator,Order.operator,Module.End.mul_apply,Module.End.mul_apply,e.exchange hl hm,ih]

end Embedding

namespace Decomposition
variable (D : M.Decomposition) (hm : M.Rational) (A : Order n)
include hm

theorem opposition (v : ∀ i, (D.L i).V) :
    A.H M (D.join v) = D.join (fun i ↦ A.H (D.L i) (v i)) := by
  rw [join,map_sum,join]
  exact sum_congr rfl (fun i _ ↦ (D.emb i).opposition (D.simple i).rational hm A _)

theorem opposition_pair (v w : ∀ i, (D.L i).V) :
    ⟪A.H M (D.join v),D.join w⟫_ℂ = ∑ j, ⟪A.H (D.L j) (v j),w j⟫_ℂ := by
  rw [D.opposition hm A,D.pair_join]

end Decomposition
end Upq.Angular.Space
