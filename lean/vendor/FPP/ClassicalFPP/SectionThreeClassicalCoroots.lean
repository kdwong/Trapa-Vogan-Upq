import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.RootSystem.RootPositive
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section

open scoped BigOperators Classical
open Module

namespace ClassicalFPP.SectionThree

variable {R ι κ V N : Type*} [Field R] [CharZero R] [Fintype ι] [Fintype κ]
  [AddCommGroup V] [Module R V] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R V N) [P.IsRootSystem] (B : P.InvariantForm)

/-- Reflection invariance determines the coroot functional on the entire
weight space, since the roots span that space. -/
theorem invariant_coroot_pairing (β : ι) (x : V) :
    B.form (P.root β) (P.root β) * P.coroot' β x = 2 * B.form x (P.root β) := by
  have hlinear : (2 : R) • B.form.flip (P.root β) =
      B.form (P.root β) (P.root β) • P.coroot' β := by
    apply LinearMap.ext_on_range (RootPairing.IsRootSystem.span_root_eq_top (P := P))
    intro α
    change 2 * B.form (P.root α) (P.root β) =
      B.form (P.root β) (P.root β) * P.coroot' β (P.root α)
    rw [P.root_coroot'_eq_pairing]
    exact (B.two_mul_apply_root_root α β).trans (mul_comm _ _)
  exact (LinearMap.congr_fun hlinear x).symm

variable (e : Basis κ R V) (c : R) (hc : c ≠ 0)
  (he : ∀ i j, B.form (e i) (e j) = if i = j then c else 0)

include he in
/-- Evaluation against an orthogonal coordinate vector. -/
theorem invariant_form_coordinate (x : V) (i : κ) :
    B.form x (e i) = c * e.repr x i := by
  classical
  calc
    _ = B.form (∑ j, e.repr x j • e j) (e i) := by rw [e.sum_repr x]
    _ = _ := by
      rw [map_sum, LinearMap.sum_apply]
      simp [map_smul, LinearMap.smul_apply, he,
        mul_ite, mul_comm]

include hc he

/-- The coroot of e_i − e_j is the difference of the two coordinate functionals. -/
theorem coroot_pairing_of_difference (β : ι) (i j : κ) (hij : i ≠ j)
    (hroot : P.root β = e i - e j) (x : V) :
    P.coroot' β x = e.repr x i - e.repr x j := by
  have hnorm : B.form (P.root β) (P.root β) = 2 * c := by
    simp [hroot, map_sub, LinearMap.sub_apply, he, hij, hij.symm] <;> ring
  have hvalue : B.form x (P.root β) = c * (e.repr x i - e.repr x j) := by
    rw [hroot, map_sub, invariant_form_coordinate P B e c he,
      invariant_form_coordinate P B e c he]
    ring
  have h := invariant_coroot_pairing P B β x
  rw [hnorm, hvalue] at h
  apply (mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : R) ≠ 0) hc))
  calc
    _ = 2 * (c * (e.repr x i - e.repr x j)) := h
    _ = _ := by ring

/-- The coroot of e_i + e_j is the sum of the two coordinate functionals. -/
theorem coroot_pairing_of_sum (β : ι) (i j : κ) (hij : i ≠ j)
    (hroot : P.root β = e i + e j) (x : V) :
    P.coroot' β x = e.repr x i + e.repr x j := by
  have hnorm : B.form (P.root β) (P.root β) = 2 * c := by
    simp [hroot, map_add, LinearMap.add_apply, he, hij, hij.symm] <;> ring
  have hvalue : B.form x (P.root β) = c * (e.repr x i + e.repr x j) := by
    rw [hroot, map_add, invariant_form_coordinate P B e c he,
      invariant_form_coordinate P B e c he]
    ring
  have h := invariant_coroot_pairing P B β x
  rw [hnorm, hvalue] at h
  apply (mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : R) ≠ 0) hc))
  calc
    _ = 2 * (c * (e.repr x i + e.repr x j)) := h
    _ = _ := by ring

/-- The type B short-root coroot is twice the coordinate functional. -/
theorem coroot_pairing_of_axis (β : ι) (i : κ) (hroot : P.root β = e i) (x : V) :
    P.coroot' β x = 2 * e.repr x i := by
  have h := invariant_coroot_pairing P B β x
  rw [hroot, he, if_pos rfl, invariant_form_coordinate P B e c he] at h
  apply (mul_left_cancel₀ hc)
  exact h.trans (by ring)

/-- The type C long-root coroot is the coordinate functional. -/
theorem coroot_pairing_of_double_axis (β : ι) (i : κ)
    (hroot : P.root β = (2 : R) • e i) (x : V) :
    P.coroot' β x = e.repr x i := by
  have hnorm : B.form (P.root β) (P.root β) = 4 * c := by
    simp [hroot, map_smul, LinearMap.smul_apply, he] <;> ring
  have hvalue : B.form x (P.root β) = 2 * (c * e.repr x i) := by
    rw [hroot, map_smul, invariant_form_coordinate P B e c he]
    rfl
  have h := invariant_coroot_pairing P B β x
  rw [hnorm, hvalue] at h
  apply (mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : R) ≠ 0) hc))
  exact h.trans (by ring)

end ClassicalFPP.SectionThree
