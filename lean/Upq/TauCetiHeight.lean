/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Adapted from TauCeti/Algebra/Lie/GeneralLinear/Uniqueness.lean,
9a5cc9ccf8e5dc29d6fd1e212de824ac8db53632, for two compact rows.
-/
import Upq.CompactResolution
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Separating the generating highest space from all lowered vectors -/

noncomputable section
namespace Upq.Compact
open Finset Module
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {E : Action p q V} {μ : Dominant p q}

def level : Index p q → ℤ := Sum.elim (fun i ↦ i.val) (fun j ↦ j.val)

def levels (E : Action p q V) : Module.End ℂ V :=
  ∑ i, (level i : ℂ) • E i i

def degreeOf (μ : Dominant p q) : ℂ :=
  ∑ i, (level i : ℂ) * (entry μ.val i : ℂ)

def later (E : Action p q V) (μ : Dominant p q) :=
  ⨆ (k : ℤ) (_ : 0 < k), (levels E).eigenspace (degreeOf μ + (k : ℂ))

theorem top_level {v : V} (hv : v ∈ highest E μ) :
    v ∈ (levels E).eigenspace (degreeOf μ) := by
  rw [Module.End.mem_eigenspace_iff,levels,degreeOf,LinearMap.sum_apply,sum_smul]
  apply sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply,hv i i (by cases i <;> exact le_rfl),if_pos rfl,smul_smul]

theorem top_disjoint : Disjoint (highest E μ) (later E μ) := by
  have hne : degreeOf μ ∉ {z : ℂ | z ≠ degreeOf μ} := by simp
  refine Disjoint.mono (fun _ h ↦ top_level h) ?_
    ((Module.End.eigenspaces_iSupIndep (levels E)).disjoint_biSup hne)
  refine iSup₂_le fun k hk ↦ ?_
  have hmem : degreeOf μ + (k : ℂ) ∈ {z : ℂ | z ≠ degreeOf μ} := by simp [hk.ne']
  exact le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ {z : ℂ | z ≠ degreeOf μ}) ↦
    (levels E).eigenspace z) _ hmem

theorem lower_moves (hr : Rational E) {a b : Index p q} (hab : Precedes b a)
    (hne : a ≠ b) {v : V} (hv : v ∈ highest E μ ⊔ later E μ) : E a b v ∈ later E μ := by
  have hp : 0 < level a - level b := by
    rcases a with a|a <;> rcases b with b|b <;> try exact False.elim hab
    all_goals
      change b ≤ a at hab
      have he := hab.lt_of_ne (fun h ↦ hne (by rw [h]))
      simp only [level,Sum.elim_inl,Sum.elim_inr]
      omega
  have key (k : ℤ) (hk : 0 ≤ k) (w : V)
      (hw : w ∈ (levels E).eigenspace (degreeOf μ + (k : ℂ))) :
      E a b w ∈ later E μ := by
    apply (le_iSup₂ (f := fun (j : ℤ) (_ : 0 < j) ↦
      (levels E).eigenspace (degreeOf μ + (j : ℂ))) (k + (level a - level b)) (by omega))
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    have h (i : Index p q) :
        (level i : ℂ) • E i i (E a b w) = E a b ((level i : ℂ) • E i i w) +
          ((if i = a then (level a : ℂ) • E a b w else 0) -
           (if i = b then (level b : ℂ) • E a b w else 0)) := by
      rw [sub_eq_iff_eq_add.mp (hr.bracket i i a b rfl (same_row hab).symm w),map_smul,
        smul_add,smul_sub,add_comm]
      split_ifs <;> subst_vars <;> simp
    simp only [levels,LinearMap.sum_apply,LinearMap.smul_apply] at hw ⊢
    rw [sum_congr rfl (fun i _ ↦ h i),sum_add_distrib,← map_sum,hw,map_smul,sum_sub_distrib]
    simp [Int.cast_add,Int.cast_sub,add_smul,sub_smul,add_assoc]
  have hle : highest E μ ⊔ later E μ ≤ (later E μ).comap (E a b) := by
    refine sup_le (fun w hw ↦ key 0 le_rfl w (by simpa using top_level hw)) ?_
    exact iSup₂_le fun k hk w hw ↦ key k hk.le w hw
  exact hle hv

end Upq.Compact
