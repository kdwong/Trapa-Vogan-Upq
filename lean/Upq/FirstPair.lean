import Upq.DualPowerAction
import Upq.PairedMetric

/-! # Moving the dual factor next to the first defining factor -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Space
variable (L)

abbrev carried (d : ℕ) := L.contragredient.power d

def frontPair (d : ℕ) : (L.carried (d+1)).V →ₗ[ℂ] (L.power d).paired.V :=
  (L.carried d).tensorMap (L.power d).contragredient (L.outerDual d)

def undoPair (d : ℕ) : (L.power d).paired.V →ₗ[ℂ] (L.carried (d+1)).V :=
  (L.power d).contragredient.tensorMap (L.carried d) (L.innerDual d)

theorem pair_undo (w : (L.power d).paired.V) : L.frontPair d (L.undoPair d w) = w := by
  apply (L.power d).contragredient.bundle_ext
  intro i
  exact L.outer_inner ((L.power d).contragredient.component i w)

theorem undo_pair (w : (L.carried (d+1)).V) : L.undoPair d (L.frontPair d w) = w := by
  apply (L.carried d).bundle_ext
  intro i
  exact L.inner_outer ((L.carried d).component i w)

def pairEmbedding (d : ℕ) : (L.carried (d+1)).Embedding (L.power d).paired :=
  (L.outerEmbedding d).tensor

theorem pair_equiv (d : ℕ) (i j : Fin n) (w : (L.carried (d+1)).V) :
    (L.power d).paired.E i j (L.frontPair d w) =
      L.frontPair d ((L.carried (d+1)).E i j w) := (L.pairEmbedding d).equiv _ _ _

theorem undo_equiv (d : ℕ) (i j : Fin n) (w : (L.power d).paired.V) :
    (L.carried (d+1)).E i j (L.undoPair d w) =
      L.undoPair d ((L.power d).paired.E i j w) := tensor_equiv _ (L.inner_equiv d) _ _ _

theorem pair_inner (p q : (L.carried (d+1)).V) :
    ⟪L.frontPair d p,L.frontPair d q⟫_ℂ = ⟪p,q⟫_ℂ := (L.pairEmbedding d).isometry _ _

theorem pair_inj (d : ℕ) : Function.Injective (L.frontPair d) := (L.pairEmbedding d).injective

theorem front_entry (w : (L.carried (d+1)).V) (i j : Fin n) (a : Indices d n) :
    L.entry a ((L.power d).component j ((L.power d).contragredient.component i
      (L.frontPair d w))) = L.component j (L.contragredient.entry (Fin.cons i a) w) := by
  rw [entry_cons]
  exact L.outerDual_entry _ _ _

end Space
end Upq.Angular
