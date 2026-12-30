import Upq.ThreadDual
import Upq.TensorPermutation

/-! # The change of tensor order is a compact isomorphism -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Space
variable (L)

theorem outer_equiv (d : ℕ) (i j : Fin n) (v : (L.contragredient.power d).V) :
    (L.power d).contragredient.E i j (L.outerDual d v) =
    L.outerDual d ((L.contragredient.power d).E i j v) := by
  apply (L.power d).bundle_ext
  intro k
  apply L.entries_ext
  intro a
  rw [contragredient_apply,map_sub,entry_unit,outerDual_entry,outerDual_entry,
    entry_unit,map_add,contragredient_apply,map_sum]
  simp only [apply_ite (L.entry _),apply_ite (L.component k),map_zero,outerDual_entry]
  abel

theorem inner_equiv (d : ℕ) (i j : Fin n) (v : (L.power d).Bundle) :
    (L.contragredient.power d).E i j (L.innerDual d v) =
    L.innerDual d ((L.power d).contragredient.E i j v) := by
  have h := congrArg (L.innerDual d) (L.outer_equiv d i j (L.innerDual d v))
  rw [outer_inner,inner_outer] at h
  exact h.symm

def outerEmbedding (d : ℕ) : Embedding (L.contragredient.power d) (L.power d).contragredient :=
  ⟨L.outerDual d,L.outer_isometry,L.outer_equiv d⟩

theorem outer_permute (σ : Perm (Fin d)) (v : (L.contragredient.power d).V) :
    L.outerDual d (L.contragredient.shuffle σ v) =
      (L.power d).tensorMap (L.power d) (L.shuffle σ) (L.outerDual d v) := by
  apply (L.power d).bundle_ext
  intro k
  apply L.entries_ext
  intro a
  rw [tensor_component,outerDual_entry,entry_shuffle,entry_shuffle,outerDual_entry]

theorem outer_swap (v : (L.contragredient.power (d+1)).V) :
    L.outerDual (d+1) v = (L.power d).trade
      ((L.contragredient.power d).tensorMap (L.power d).contragredient (L.outerDual d) v) := by
  apply (L.power (d+1)).bundle_ext
  intro k
  apply (L.power d).bundle_ext
  intro i
  apply L.entries_ext
  intro a
  rw [← L.entry_cons,L.outerDual_entry,L.contragredient.entry_cons]
  exact (L.outerDual_entry _ k a).symm

end Space
end Upq.Angular
