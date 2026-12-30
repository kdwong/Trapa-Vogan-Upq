import Upq.FirstPair

/-! # The dual polynomial with additional defining positions -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Order

theorem tensor_Q (A : Order n) (f : L.V →ₗ[ℂ] N.V)
    (hf : ∀ i j v, N.E i j (f v) = f (L.E i j v)) (z : ℝ) (w : L.Bundle) :
    A.Q N z (L.tensorMap N f w) = L.tensorMap N f (A.Q L z w) := by
  have he : A.coUp N A.upperEnd z (L.tensorMap N f w) =
      L.tensorMap N f (A.coUp L A.upperEnd z w) := by
    apply N.bundle_ext
    intro i
    simp only [coUp_apply,tensor_component,hf,map_add,map_sum,map_smul,apply_ite f,map_zero]
  rw [Q,Q,coOriented,coOriented,Module.End.mul_apply,Module.End.mul_apply,he]
  apply N.bundle_ext
  intro i
  simp only [coDown_apply,tensor_component,hf,map_add,map_sum,map_smul,apply_ite f,map_zero]

variable (A L)

def carriedQ (d : ℕ) (z : ℝ) : Module.End ℂ (L.carried d).V :=
  L.innerDual d ∘ₗ A.Q (L.power d) z ∘ₗ L.outerDual d

theorem outer_Q (w : (L.carried d).V) (z : ℝ) :
    L.outerDual d (A.carriedQ L d z w) = A.Q (L.power d) z (L.outerDual d w) := by
  rw [carriedQ,comp_apply,comp_apply,outer_inner]

theorem pair_Q (w : (L.carried (d+1)).V) (z : ℝ) :
    L.frontPair d (A.carriedQ L (d+1) z w) = A.QQ (L.power d) z (L.frontPair d w) := by
  have he := A.outer_Q L w z
  rw [outer_swap,outer_swap] at he
  have h := congrArg (L.power d).trade he
  rw [trade_twice] at h
  exact h

theorem permute_Q (σ : Perm (Fin d)) (w : (L.carried d).V) (z : ℝ) :
    L.contragredient.shuffle σ (A.carriedQ L d z w) =
    A.carriedQ L d z (L.contragredient.shuffle σ w) := by
  apply (L.outerEmbedding d).injective
  change L.outerDual d _ = L.outerDual d _
  rw [L.outer_permute,A.outer_Q,A.outer_Q,L.outer_permute,tensor_Q _ _ (L.shuffle_equiv _)]

theorem carried_weight (hl : L.Rational) {w : (L.carried d).V}
    (hw : w ∈ (L.carried d).weight A.γ) (z : ℝ) :
    A.carriedQ L d z w ∈ (L.carried d).weight A.γ :=
  map_weight (L.innerDual d) (L.inner_equiv d) (A.Q_weight (hl.power d)
    (map_weight _ (L.outer_equiv d) hw) z)

end Order
end Upq.Angular
