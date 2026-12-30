import ClassicalFPP.RationalScalarCoordinates
import Mathlib.Data.Set.Finite.List

/-! Finite support of opposite monomial coordinates for rational coinduction. -/

noncomputable section

open TauCeti.Comodule Module Module.End

set_option autoImplicit false

namespace ClassicalFPP.RationalComodule

variable {B V W J : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]
  [AddCommGroup W] [Module ℂ W]

/-- If each grading eigenvalue occurs at only finitely many coordinates,
then each rational vector has finite support in those coordinates. -/
theorem finite_support_of_scalar_coordinates
    (t : AlgebraicGroupLieAlgebra ℂ B) (F : V →ₗ[ℂ] (J → W))
    (hF : Function.Injective F) (w : J → ℂ)
    (h : ∀ v j, F (coactComponent (tangentFunctional B t) v) j = w j • F v j)
    (hw : ∀ z : ℂ, {j | w j = z}.Finite) (v : V) :
    {j | F v j ≠ 0}.Finite := by
  let A : Module.End ℂ V := coactComponent (tangentFunctional B t)
  have hfull : (⨆ z : ℂ, A.eigenspace z) = ⊤ :=
    eigenspaces_eq_top_of_scalar_coordinates t F hF w h
  have hv : v ∈ ⨆ z : ℂ, A.eigenspace z := hfull.symm ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | zero => simp
  | add x y _ _ hx hy =>
    apply (hx.union hy).subset
    intro j hj
    change F (x + y) j ≠ 0 at hj
    by_cases hxj : F x j = 0
    · right
      change F y j ≠ 0
      simpa only [map_add, Pi.add_apply, hxj, zero_add] using hj
    · exact Or.inl hxj
  | mem z x hx =>
    apply (hw z).subset
    intro j hj
    change F x j ≠ 0 at hj
    change w j = z
    have he := h x j
    change F (A x) j = _ at he
    rw [mem_eigenspace_iff.mp hx, map_smul, Pi.smul_apply] at he
    refine sub_eq_zero.mp ((smul_eq_zero.mp ?_).resolve_right hj)
    rw [sub_smul, ← he, sub_self]

theorem finite_opposite_monomial_weight [Finite J]
    (wt : J → ℂ) (hwt : ∀ j, (wt j).re < 0) (s z : ℂ) :
    {a : List J | s - (a.map wt).sum = z}.Finite := by
  classical
  let := Fintype.ofFinite J
  let S := insert 1 (Finset.univ.image (fun j : J ↦ -(wt j).re))
  let ε := S.min' (Finset.insert_nonempty _ _)
  have hε : 0 < ε := by
    have he : ε ∈ S := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp he with he | he
    · rw [he]
      exact zero_lt_one
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he
      rw [← hj]
      exact neg_pos.mpr (hwt j)
  have hneg (j : J) : (wt j).re ≤ -ε := by
    have hj : -(wt j).re ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    linarith [Finset.min'_le S (-(wt j).re) hj]
  have hsum (a : List J) : ((a.map wt).sum).re ≤ -(ε * (a.length : ℝ)) := by
    induction a with
    | nil => simp
    | cons j a ih =>
      simp only [List.map_cons, List.sum_cons, Complex.add_re, List.length_cons,
        Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      linarith [hneg j]
  obtain ⟨N, hN⟩ := exists_nat_ge ((z.re - s.re) / ε)
  apply (List.finite_length_le J N).subset
  intro a ha
  change s - (a.map wt).sum = z at ha
  have he := congrArg Complex.re ha
  rw [Complex.sub_re] at he
  have hb : ε * (a.length : ℝ) ≤ z.re - s.re := by linarith [hsum a]
  change a.length ≤ N
  have hN' : ε * (a.length : ℝ) ≤ ε * (N : ℝ) :=
    hb.trans (by simpa only [mul_comm] using (div_le_iff₀ hε).mp hN)
  exact_mod_cast le_of_mul_le_mul_left hN' hε

/-- A rational vector has only finitely many nonzero evaluations on
opposite monomials when the opposite basis is finite and its grading
eigenvalues have negative real part. -/
theorem finite_support_of_opposite_monomial_coordinates [Finite J]
    (t : AlgebraicGroupLieAlgebra ℂ B) (F : V →ₗ[ℂ] (List J → W))
    (hF : Function.Injective F) (wt : J → ℂ) (hwt : ∀ j, (wt j).re < 0) (s : ℂ)
    (h : ∀ v a, F (coactComponent (tangentFunctional B t) v) a =
      (s - (a.map wt).sum) • F v a) (v : V) :
    {a | F v a ≠ 0}.Finite :=
  finite_support_of_scalar_coordinates t F hF (fun a ↦ s - (a.map wt).sum) h
    (finite_opposite_monomial_weight wt hwt s) v

end ClassicalFPP.RationalComodule

