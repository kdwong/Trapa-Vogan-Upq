import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section

open scoped DirectSum

namespace ClassicalFPP

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)

/-- A positive and negative decomposition of the restriction of a Hermitian form. -/
structure HermitianSignatureDecomposition (S : Submodule ℂ V) where
  positive : Submodule ℂ S
  negative : Submodule ℂ S
  complement : IsCompl positive negative
  orthogonal : ∀ x ∈ positive, ∀ y ∈ negative, b (x : V) (y : V) = 0
  positiveDefinite : ∀ x ∈ positive, x ≠ 0 → 0 < (b (x : V) (x : V)).re
  negativeDefinite : ∀ x ∈ negative, x ≠ 0 → (b (x : V) (x : V)).re < 0

namespace HermitianSignatureDecomposition

variable {b} {S : Submodule ℂ V} [FiniteDimensional ℂ S]
  (d : HermitianSignatureDecomposition b S)

/-- The positive dimension minus the negative dimension. -/
def signature : ℤ :=
  (Module.finrank ℂ d.positive : ℤ) - Module.finrank ℂ d.negative

/-- Equality of signature and dimension forces positivity on the whole summand. -/
theorem positive_of_signature_eq (h : d.signature = Module.finrank ℂ S) :
    ∀ x : S, x ≠ 0 → 0 < (b (x : V) (x : V)).re := by
  have hdim := Submodule.finrank_add_eq_of_isCompl d.complement
  have hzero : Module.finrank ℂ d.negative = 0 := by
    unfold signature at h
    omega
  have hn : d.negative = ⊥ := Submodule.finrank_eq_zero.mp hzero
  have hp : d.positive = ⊤ := by
    have hs : d.positive ⊔ d.negative = ⊤ := d.complement.sup_eq_top
    simpa only [hn, sup_bot_eq] using hs
  exact fun x hx ↦ d.positiveDefinite x (hp.symm ▸ Submodule.mem_top) hx

end HermitianSignatureDecomposition

/-- A form positive on each summand of an orthogonal algebraic direct sum is positive. -/
theorem positiveDefinite_of_orthogonalDirectSum {ι : Type*} [DecidableEq ι]
    (S : ι → Submodule ℂ V) (hS : DirectSum.IsInternal S)
    (horth : ∀ i j, i ≠ j → ∀ (x : S i) (y : S j), b (x : V) (y : V) = 0)
    (hpos : ∀ i (x : S i), x ≠ 0 → 0 < (b (x : V) (x : V)).re) :
    ∀ x : V, x ≠ 0 → 0 < (b x x).re := by
  classical
  let _ := hS.chooseDecomposition
  intro x hx
  let d := DirectSum.decompose S x
  let I := d.support
  let v : ι → V := fun i ↦ (d i : V)
  have hs : (∑ i ∈ I, v i) = x := DirectSum.sum_support_decompose S x
  have hn : I.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hs
    exact hx hs.symm
  have hd (i : ι) (hi : i ∈ I) : (∑ j ∈ I, b (v j) (v i)) = b (v i) (v i) :=
    Finset.sum_eq_single_of_mem i hi fun j _ hji ↦ horth j i hji (d j) (d i)
  calc
    0 < ∑ i ∈ I, (b (v i) (v i)).re :=
      Finset.sum_pos (fun i hi ↦ hpos i (d i) (DFinsupp.mem_support_iff.mp hi)) hn
    _ = (b x x).re := by
      rw [← hs, map_sum]
      simp only [LinearMap.sum_apply, map_sum]
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun i hi ↦ congrArg Complex.re (hd i hi).symm

/-- For an orthogonal sum of finite-dimensional summands, agreement of the signature
and ordinary dimensions on every summand implies positivity of the form. -/
theorem positiveDefinite_of_signature_eq_dimension {ι : Type*} [DecidableEq ι]
    (S : ι → Submodule ℂ V) [∀ i, FiniteDimensional ℂ (S i)]
    (hS : DirectSum.IsInternal S)
    (horth : ∀ i j, i ≠ j → ∀ (x : S i) (y : S j), b (x : V) (y : V) = 0)
    (d : ∀ i, HermitianSignatureDecomposition b (S i))
    (hsig : ∀ i, (d i).signature = Module.finrank ℂ (S i)) :
    ∀ x : V, x ≠ 0 → 0 < (b x x).re :=
  positiveDefinite_of_orthogonalDirectSum b S hS horth
    (fun i ↦ (d i).positive_of_signature_eq (hsig i))

end ClassicalFPP
