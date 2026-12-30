import Upq.RaisingDegree

/-! # The graded compact representation on polynomial vectors -/

noncomputable section
open ClassicalFPP Finset
namespace Upq
open Upq.Compact

/-- A graded compact representation with the column weights of the Fock
space. In each column the monomial degree is the sum of the numbers
of defining and dual variables, while the weight is their difference
relative to the weight of the constant polynomial. The multiplicity
factors for the other group are unrestricted. -/
structure PolynomialSpace (r s : ℕ) (a b : ℤ) where
  V : Type
  [add : AddCommGroup V]
  [module : Module ℂ V]
  E : Action r s V
  rational : Rational E
  grade : ℝ → Submodule ℂ V
  stable : ∀ d, Stable E (grade d)
  monomial : ∀ d (η : UnitaryWeight r s) x, x ∈ grade d → HasWeight E η x → x ≠ 0 →
    ∃ u v : Index r s → ℕ, (∀ i, entry η i - entry (vacuum r s a b) i = (u i : ℝ) - v i) ∧
      d = ∑ i, ((u i : ℝ) + v i)

attribute [instance] PolynomialSpace.add PolynomialSpace.module

namespace PolynomialSpace
variable {r s : ℕ} {a b : ℤ} (P : PolynomialSpace r s a b)

/-- The highest weight space in the minimum possible degree. -/
def initial (η : Dominant r s) :=
  P.grade (degree a b η.val) ⊓ highest P.E η

theorem degree_le {x : P.V} {d : ℝ} {η : UnitaryWeight r s}
    (hd : x ∈ P.grade d) (hw : HasWeight P.E η x) (h0 : x ≠ 0) :
    degree a b η ≤ d := by
  obtain ⟨u,v,he,rfl⟩ := P.monomial d η x hd hw h0
  apply sum_le_sum
  intro i _
  rw [he i]
  exact abs_sub_le_iff.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (v i)],
    by linarith [Nat.cast_nonneg (α := ℝ) (u i)]⟩

theorem kill_across_vacuum {x : P.V} {η : Dominant r s}
    (hd : x ∈ P.grade (degree a b η.val)) (hw : HasWeight P.E η.val x)
    {i j : Index r s} (hij : Precedes i j) (hne : i ≠ j)
    (h : entry η.val i = entry (vacuum r s a b) i ∨ entry η.val j = entry (vacuum r s a b) j) :
    P.E i j x = 0 := by
  by_contra hx
  have he := P.degree_le (P.stable _ i j (same_row hij) x hd)
    (raised_weight P.rational hw (same_row hij)) hx
  rw [raising_degree a b η hij hne h] at he
  linarith

/-- Extension by constants in one additional column of each sign. -/
structure Inclusion (R : PolynomialSpace (r+1) (s+1) a b) (c : Columns r s) where
  map : P.V →ₗ[ℂ] R.V
  injective : Function.Injective map
  grade : ∀ d x, x ∈ P.grade d → map x ∈ R.grade d
  old : ∀ i j, sign i = sign j → ∀ x,
    R.E (c.old i) (c.old j) (map x) = map (P.E i j x)
  top : ∀ x, R.E (.inl c.top) (.inl c.top) (map x) = (a : ℂ) • map x
  bottom : ∀ x, R.E (.inr c.bottom) (.inr c.bottom) (map x) = (b : ℂ) • map x

end PolynomialSpace
end Upq
