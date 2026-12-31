import ClassicalFPP.DiagonalLaurentTangent
import ClassicalFPP.SectionFourLemma47DiagonalCoordinate
import Upq.Aq.LeviReductive
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Upq.Aq.CompactTangent
import Upq.Aq.FrameAction

/-! # Logarithmic derivatives of algebraic characters of the multiplicative group -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}
open CategoryTheory

namespace Diagonal
open LaurentPolynomial
local notation "ℒ" => LaurentPolynomial ℂ

theorem monomial {f : ℒ} (h : IsUnit f) :
    ∃ (c : ℂ) (m : ℤ), f = C c * T m := by
  obtain ⟨g,hg⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨a,p,hp⟩ := exists_T_pow f
  obtain ⟨b,q,hq⟩ := exists_T_pow g
  have he : p * q = Polynomial.X ^ (a+b) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul,hp,hq,Polynomial.toLaurent_X_pow,Nat.cast_add,T_add,
      mul_mul_mul_comm,hg,one_mul]
  obtain ⟨j,_,hj⟩ := (dvd_prime_pow Polynomial.prime_X (a+b)).mp (show p ∣ _ from ⟨q,he.symm⟩)
  obtain ⟨u,hu⟩ := hj.symm
  obtain ⟨c,_,hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  refine ⟨c,(j : ℤ) - a,?_⟩
  apply (isUnit_T (R := ℂ) a).mul_right_cancel
  rw [← hp,← hu,← hc,map_mul,Polynomial.toLaurent_X_pow,Polynomial.toLaurent_C,
    mul_assoc,← T_add,sub_add_cancel,mul_comm]

/-- Evaluation on a single coordinate of the character lattice reduces
the derivative of a normalized unit to the exponent of a Laurent monomial. -/
theorem integral {I : Type} (i : I) {x : DiagonalLaurentCoordinate I}
    (hu : IsUnit x) (hc : Coalgebra.counit (R := ℂ) x = 1) :
    ∃ m : ℤ, diagonalLaurentExponent i x = (m : ℂ) := by
  let π := AddMonoidAlgebra.mapDomainBialgHom ℂ (Pi.evalAddMonoidHom (fun _ : I ↦ ℤ) i)
  let ρ := AddMonoidAlgebra.mapDomainBialgHom ℂ (Pi.constAddMonoidHom Unit ℤ)
  have he (y : DiagonalLaurentCoordinate I) :
      diagonalLaurentExponent i y = diagonalLaurentExponent () (ρ (π y)) := by
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add,hu,hv,map_add,map_add,map_add]
    | single a b =>
      simp only [π,ρ,AddMonoidAlgebra.mapDomainBialgHom_single,diagonalLaurentExponent_single]
      rfl
  obtain ⟨c,m,h⟩ := monomial (hu.map π)
  have h₁ := (CoalgHomClass.counit_comp_apply π x).trans hc
  rw [← single_eq_C_mul_T] at h
  rw [h,AddMonoidAlgebra.counit_single] at h₁
  change c = 1 at h₁
  refine ⟨m,?_⟩
  rw [he,h]
  simp only [ρ,AddMonoidAlgebra.mapDomainBialgHom_single,diagonalLaurentExponent_single,h₁,one_mul]
  rfl

open private diagonalLaurentMatrix_comul diagonalLaurentMatrix_counit
  from ClassicalFPP.SectionFourLemma47DiagonalCoordinate in
theorem group (n : ℕ) : GroupMatrix (diagonalLaurentMatrix n) :=
  ⟨diagonalLaurentMatrix_comul n,diagonalLaurentMatrix_counit n⟩

end Diagonal

/-! ## Integral weights on each diagonal matrix unit -/

namespace Parabolic
variable (P : Parabolic G J)
local notation "𝓘" => Fin (p+q)

def diagonal (i : 𝓘) : P.levi := P.unitAt (i := i) rfl

theorem diagonal_matrix (i : 𝓘) :
    G.coords.lie (P.diagonal i).val = Matrix.single i i 1 :=
  P.matrix_unit (i := i) rfl

open Diagonal

/-- A single diagonal torus supplying all the diagonal tangent vectors. -/
theorem diagonal_torus :
    ∃ f : P.B →ₐc[ℂ] DiagonalLaurentCoordinate 𝓘, ∀ i : 𝓘,
      ∃ D, P.pair.inclusion D = P.diagonal i ∧ ∀ b : P.B,
        tangentFunctional P.B D b = diagonalLaurentExponent i (f b) := by
  have h (a b : 𝓘) (hab : a ≠ b) : diagonalLaurentMatrix (p+q) a b = 0 :=
    Matrix.diagonal_apply_ne _ hab
  let φ := Rows.coordinate (Diagonal.group (p+q))
    (fun a b hab ↦ h a b (fun e ↦ hab (by rw [e]))) G
  have hφ (a b) : φ (G.coords.compactCoordinateMatrix a b) = diagonalLaurentMatrix (p+q) a b :=
    Rows.coordinate_entry _ _ _ _ _
  obtain ⟨f,hf⟩ := P.realized.descend φ (fun a b hab ↦
    (hφ a b).trans (h a b (fun e ↦ hab (congrArg P.layout.block e))))
  refine ⟨f,fun i ↦ ?_⟩
  let D := coordinateTangentMap f (diagonalLaurentTangent i)
  have hD (b : P.B) : tangentFunctional P.B D b = diagonalLaurentExponent i (f b) := by
    unfold D
    rw [coordinateTangentMap_functional,LinearMap.comp_apply,diagonalLaurentTangent_functional]
    rfl
  refine ⟨D,Subtype.ext (G.coords.lie.injective ?_),hD⟩
  · change G.coords.lie (P.pair.inclusion D).val = G.coords.lie (P.diagonal i).val
    rw [P.diagonal_matrix,P.tangent_inclusion]
    ext a b
    change G.coords.lie (P.realized.ambient.inclusion D) a b = _
    rw [P.realized.ambient_entries,hD,hf,hφ]
    by_cases hab : a = b
    · subst b
      simp [diagonalLaurentMatrix,Matrix.single_apply,Pi.single_apply]
    have hn : i = a → i ≠ b := fun h₁ h₂ ↦ hab (h₁.symm.trans h₂)
    simpa [h a b hab,Matrix.single_apply] using hn

theorem integral_tangent (i : 𝓘) :
    ∃ D, P.pair.inclusion D = P.diagonal i ∧ ∀ u : P.B,
      IsUnit u → Coalgebra.counit (R := ℂ) u = 1 →
        ∃ m : ℤ, tangentFunctional P.B D u = (m : ℂ) := by
  obtain ⟨f,hf⟩ := P.diagonal_torus
  obtain ⟨D,hD,he⟩ := hf i
  refine ⟨D,hD,fun u hu hc ↦ ?_⟩
  rw [he]
  exact integral i (hu.map f) ((CoalgHomClass.counit_comp_apply f u).trans hc)

end Parabolic

end Upq.Aq

end
