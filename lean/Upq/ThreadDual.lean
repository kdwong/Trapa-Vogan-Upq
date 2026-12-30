import Upq.Trade
import Upq.TensorEntries

/-! # Moving the dual position past a tensor power -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Space
variable (L)

/-- The dual index becomes the outermost index. -/
def outerDual (d : ℕ) : (L.contragredient.power d).V →ₗ[ℂ] (L.power d).Bundle :=
  (L.power d).assemble fun i ↦ L.fill fun a ↦ L.component i ∘ₗ L.contragredient.entry a

/-- The inverse change of order. -/
def innerDual (d : ℕ) : (L.power d).Bundle →ₗ[ℂ] (L.contragredient.power d).V :=
  L.contragredient.fill fun a ↦ L.assemble fun i ↦ L.entry a ∘ₗ (L.power d).component i

theorem outerDual_entry (v : (L.contragredient.power d).V) (i : Fin n) (a : Indices d n) :
    L.entry a ((L.power d).component i (L.outerDual d v)) =
    L.component i (L.contragredient.entry a v) := by
  rw [outerDual,assemble_apply,entry_fill]; rfl

theorem innerDual_entry (v : (L.power d).Bundle) (i : Fin n) (a : Indices d n) :
    L.component i (L.contragredient.entry a (L.innerDual d v)) =
    L.entry a ((L.power d).component i v) := by
  rw [innerDual,entry_fill,assemble_apply]; rfl

theorem outer_inner (v : (L.power d).Bundle) : L.outerDual d (L.innerDual d v) = v := by
  apply (L.power d).bundle_ext
  intro i
  exact L.entries_ext fun a ↦ by rw [outerDual_entry,innerDual_entry]

theorem inner_outer (v : (L.contragredient.power d).V) : L.innerDual d (L.outerDual d v) = v := by
  apply L.contragredient.entries_ext
  intro a
  exact L.bundle_ext fun i ↦ by rw [innerDual_entry,outerDual_entry]

theorem outer_isometry (v w : (L.contragredient.power d).V) :
    ⟪L.outerDual d v,L.outerDual d w⟫_ℂ = ⟪v,w⟫_ℂ := by
  rw [(L.power d).bundle_inner,L.contragredient.power_inner]
  simp_rw [L.power_inner,L.outerDual_entry]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ (L.bundle_inner _ _).symm

end Space
end Upq.Angular
