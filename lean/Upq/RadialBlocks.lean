import Upq.CofactorStep
import Upq.PassagePolynomial

/-! # Triangular endomorphisms for a decomposition into radial blocks -/

noncomputable section
open LinearMap Finset
namespace Upq
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

/-- A decomposition of the identity by mutually disjoint projections. -/
structure Resolution (π : Fin n → Module.End ℂ V) : Prop where
  total : ∀ x, ∑ i, π i x = x
  disjoint : ∀ {i j}, i ≠ j → ∀ x, π i (π j x) = 0

namespace Resolution
variable {π : Fin n → Module.End ℂ V} (h : Resolution π)
include h

theorem project (i) (x : V) : π i (π i x) = π i x := by
  calc
    _ = ∑ j, π i (π j x) := (sum_eq_single i
      (fun j _ hj ↦ h.disjoint hj.symm x) (by simp)).symm
    _ = _ := by rw [← map_sum,h.total]

theorem ext {x y : V} (he : ∀ i, π i x = π i y) : x = y :=
  (h.total x).symm.trans ((sum_congr rfl (fun i _ ↦ he i)).trans (h.total y))

end Resolution
namespace Angular.Order

structure BlockUpper (A : Order n) (π : Fin n → Module.End ℂ V)
    (D : Module.End ℂ V) (d : Fin n → ℝ) : Prop where
  diag : ∀ i x, π i (D (π i x)) = (d i:ℂ) • π i x
  zero : ∀ {i j}, A.earlier i j → ∀ x, π j (D (π i x)) = 0

structure RadialBlocks (A : Order n) (π : Fin n → Module.End ℂ V)
    (D E K : Module.End ℂ V) (ν h : Fin n → ℝ) : Prop where
  parts : Resolution π
  difference : D = E+K
  upper : A.BlockUpper π D (fun i ↦ ν i + h i)
  lower : A.reverse.BlockUpper π E (fun i ↦ ν i - h i)

variable {A : Order n} {π : Fin n → Module.End ℂ V} {D E K : Module.End ℂ V}
    {ν h d : Fin n → ℝ}

theorem BlockUpper.neg (hb : A.BlockUpper π D d) {a : Fin n → ℝ}
    (he : ∀ i, a i = -d i) : A.BlockUpper π (-D) a := by
  constructor
  · intro i x
    rw [LinearMap.neg_apply,map_neg,hb.diag,he,Complex.ofReal_neg,neg_smul]
  · intro i j hij x
    rw [LinearMap.neg_apply,map_neg,hb.zero hij,neg_zero]

theorem RadialBlocks.reverse (b : A.RadialBlocks π D E K ν h) :
    A.reverse.RadialBlocks π (-E) (-D) K (-ν) h := by
  refine ⟨b.parts,by rw [b.difference]; abel,b.lower.neg ?_,?_⟩
  · intro i
    simp only [Pi.neg_apply]
    ring
  · rw [reverse_reverse]
    exact b.upper.neg (fun i ↦ by simp only [Pi.neg_apply]; ring)

theorem RadialBlocks.diagonal (b : A.RadialBlocks π D E K ν h) (i) (x : V) :
    π i (K (π i x)) = ((2*h i:ℝ):ℂ) • π i x := by
  have he := b.upper.diag i x
  rw [b.difference,LinearMap.add_apply,map_add,b.lower.diag] at he
  rw [eq_sub_of_add_eq' he,← sub_smul]
  push_cast
  ring_nf

end Angular.Order
end Upq
