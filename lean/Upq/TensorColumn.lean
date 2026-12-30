import Upq.CompactContraction
import Upq.LowerMultiplicity
import Upq.DefiningRational

/-! # Tensor adjunction written in the defining basis -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq
open Angular
variable {p n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {E : Compact.Action p n V} {L : Space n} {S : L.Bundle →ₗ[ℂ] V}
namespace Angular.Space
variable (L)

theorem insert_action (a b i : Fin n) (v : L.V) :
    L.defining.E a b (L.insertAt i v) =
      L.insertAt i (L.E a b v) + if b = i then L.insertAt a v else 0 := by
  apply L.bundle_ext
  intro j
  rw [defining_apply,map_add]
  by_cases hb : b = i
  · subst b
    simp only [if_true,insert_apply]
    split <;> simp
  · simp only [if_neg hb,map_zero,add_zero,insert_apply,if_neg (Ne.symm hb)]
    split_ifs <;> simp

theorem insert_inner (i : Fin n) (x : L.Bundle) (v : L.V) :
    ⟪x,L.insertAt i v⟫_ℂ = ⟪L.component i x,v⟫_ℂ := by
  rw [L.bundle_inner]
  rw [sum_eq_single i]
  · simp [insert_apply]
  · intro j _ hj
    simp [insert_apply,Ne.symm hj]
  · simp

def columns (R : L.Bundle →ₗ[ℂ] V) : Column n L.V V :=
  fun i ↦ R ∘ₗ L.insertAt i

def combine (R : Column n L.V V) : L.Bundle →ₗ[ℂ] V :=
  ∑ i, R i ∘ₗ L.component i

theorem combine_apply (R : Column n L.V V) (x : L.Bundle) :
    L.combine R x = ∑ i, R i (L.component i x) := by
  simp only [combine,LinearMap.sum_apply,comp_apply]

theorem combine_insert (R : Column n L.V V) (i : Fin n) (v : L.V) :
    L.combine R (L.insertAt i v) = R i v := by
  simp [combine_apply,insert_apply,apply_ite]

theorem column_ext {R T : L.Bundle →ₗ[ℂ] V}
    (h : ∀ i v, R (L.insertAt i v) = T (L.insertAt i v)) : R = T := by
  ext x
  rw [← L.decompose x,map_sum,map_sum]
  exact sum_congr rfl (fun i _ ↦ h i _)

end Angular.Space

theorem LowerMap.columns (hS : LowerMap L.defining E S) :
    Column.Equivariant (Axes.D E) L.E (L.columns S) := by
  intro a b i v
  simp only [Space.columns,comp_apply,Axes.D,hS.equiv,L.insert_action,map_add]
  split <;> simp

theorem LowerMap.columns_fixed (hS : LowerMap L.defining E S) :
    ∀ i v, FixedUpper E (L.columns S i v) :=
  fun _ _ a b ↦ hS.fixed a b _

end Upq
