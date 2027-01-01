import Upq.GridForm

/-! # The Fock metric and the exponent of the coefficient bound -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}
open PolynomialSpace
open Upq.Compact Submodule

open MvPolynomial Finset Grid

namespace Stage.Coordinates
variable {F : Stage S r s} {A : F.Actions} (C : Coordinates A a b)

variable {C} (H : C.Factors)

namespace Factors
include H

theorem expansion (g) (f k) : F.E.ω g (C.basis f) (C.basis k) =
    ∑ m ∈ f.support, ∑ n ∈ k.support, conj (coeff m f) * coeff n k * Grid.product a b g m n :=
  expand_form _ C.basis (H g) f k

theorem positive : (F.E.ω 1).Positive := by
  intro x hx
  obtain ⟨f,rfl⟩ := C.basis.surjective x
  have hf : f ≠ 0 := fun h ↦ hx (h ▸ map_zero C.basis)
  rw [H.expansion,Complex.re_sum]
  apply sum_pos _ (support_nonempty.mpr hf)
  intro m hm
  rw [sum_eq_single_of_mem m hm (fun n _ hn ↦ by rw [Grid.off_diagonal a b hn.symm,mul_zero]),
    mul_comm (conj _),Complex.mul_conj,Complex.re_ofReal_mul]
  exact mul_pos (Complex.normSq_pos.mpr (mem_support_iff.mp hm)) (Grid.diagonal a b _)

theorem bounded (hd : (r:ℤ)-s = a-b) : F.E.Bounded := by
  intro x y
  obtain ⟨f,rfl⟩ := C.basis.surjective x
  obtain ⟨k,rfl⟩ := C.basis.surjective y
  choose B hb hB using Grid.estimate_product a b hd
  refine ⟨∑ m ∈ f.support, ∑ n ∈ k.support, ‖conj (coeff m f) * coeff n k‖ * B m n,?_,?_⟩
  · exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (hb _ _)
  intro g
  rw [H.expansion,sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro m _
  rw [sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n _
  rw [norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB _ _ _) (norm_nonneg _)

end Factors
end Stage.Coordinates
end Upq.Oscillator
end
