import Upq.SplitVariable

/-! # Division by the diagonal entries in reverse triangular order -/

noncomputable section
open Filter LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Upq.Specialization
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
variable {w : List (Fin n)} {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

structure GoodDiagonal (v : Weight n) (w : List (Fin n)) (N : ℕ) (z : ℝ) : Prop where
  first : ∀ i ∈ w, (z:ℂ)-v i ≠ 0
  second : ∀ i ∉ w, ∀ q : ℕ, N ≤ q → (z:ℂ)-v i-q ≠ 0

def Swept {U : Type} [AddCommGroup U] [Module ℂ U] (N : ℕ) (S : Submodule ℂ U)
    (T : ℕ → ℕ → U →ₗ[ℂ] V) :=
  ∀ x ∈ S, Separate N (fun p q ↦ T p q x)

theorem separate_down (A : Order n) (hl : L.Rational) {z : ℝ}
    (hd : GoodDiagonal v w N z) {T : ℕ → ℕ → L.Bundle →ₗ[ℂ] V}
    (h : Swept N (L.defining.weight η)
      (fun p q ↦ T p q ∘ₗ A.down L (v + displace w p q) z)) :
    Swept N (L.defining.weight η) T := by
  have hi (k : ℕ) (i : Fin n) (hk : n - (A.σ.symm i).val ≤ k)
      (x : L.V) (hx : x ∈ L.weight (η-box i)) :
      Separate N (fun p q ↦ T p q (L.insertAt i x)) := by
    induction k generalizing i x with
    | zero => omega
    | succ k ih =>
      apply split_divide (hd.first i) (hd.second i)
      let y (j : Fin n) := if A.earlier i j then L.insertAt j (L.E i j x) else 0
      have hy (j : Fin n) (_ : j ∈ univ) : Separate N (fun p q ↦ T p q (y j)) := by
        unfold y
        split
        · rename_i hlt
          have : (A.σ.symm i).val < (A.σ.symm j).val := hlt
          exact ih j (by omega) _ (insert_term hl hx j)
        · simp only [map_zero]
          exact Separate.fixed _ _
      refine ((h _ (insert_mem hx)).add (Separate.sum univ hy)).congr ?_
      filter_upwards with p q _
      have he := congrArg (T p q) (A.down_column L (v + displace w p q) z i x)
      rw [map_add,map_sum,map_smul,Pi.add_apply,Int.cast_add,← sub_sub] at he
      exact he.symm
  intro x hx
  have hy (i : Fin n) (_ : i ∈ univ) := hi n i (Nat.sub_le _ _) _
    ((L.defining_weight _ _).mp hx i)
  refine (Separate.sum univ hy).congr ?_
  filter_upwards with p q _
  rw [← map_sum,L.decompose]

end Order
end Upq.Angular
