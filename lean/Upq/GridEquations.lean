import Upq.GridColumn

/-! # The creation and differentiation identities for the Gaussian form -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Cartan
variable {a b : ℤ}

def raised (H : Sesqui (Poly p q r s)) (j : Index r s) : Both p q → Sesqui (Poly p q r s)
  | .inl i => H.comp (LinearMap.mulLeft ℂ (X (i,j)))
  | .inr i => H.compl₂ (LinearMap.mulLeft ℂ (X (i,j)))

def lowered (H : Sesqui (Poly p q r s)) (j : Index r s) : Both p q → Sesqui (Poly p q r s)
  | .inl i => H.comp (pderiv (i,j)).toLinearMap
  | .inr i => H.compl₂ (pderiv (i,j)).toLinearMap

variable (a b : ℤ) (g : RealGroup p q) (m n : Expo p q r s) (j : Index r s)

theorem raised_mon (t : Both p q) :
    raised (form a b g) j t (mon m) (mon n) =
      remaining a b g m n j * twist j
        (Gaussian.moment (kernel g) (pair m n j + Finsupp.single t 1)) := by
  cases t with
  | inl i =>
    rw [raised,LinearMap.comp_apply,LinearMap.mulLeft_apply]
    rw [mon_X,isolate_column a b g m n _ _ j (fun _ h ↦ ⟨(powers_away m h i).1,rfl⟩),
      (pair_change m n j i).1]
  | inr i =>
    rw [raised,LinearMap.compl₂_apply,LinearMap.mulLeft_apply]
    rw [mon_X,isolate_column a b g m n _ _ j (fun _ h ↦ ⟨rfl,(powers_away n h i).1⟩),
      (pair_change m n j i).2.1]

theorem lowered_mon (t : Both p q) :
    lowered (form a b g) j t (mon m) (mon n) =
      (pair m n j t : ℂ) * (remaining a b g m n j * twist j
        (Gaussian.moment (kernel g) (pair m n j - Finsupp.single t 1))) := by
  cases t with
  | inl i =>
    change form a b g (pderiv (i,j) (mon m)) (mon n) = _
    rw [mon_partial,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,map_natCast,
      isolate_column a b g m n _ _ j (fun _ h ↦ ⟨(powers_away m h i).2,rfl⟩),
      (pair_change m n j i).2.2.1]
    rfl
  | inr i =>
    change form a b g (mon m) (pderiv (i,j) (mon n)) = _
    rw [mon_partial,map_smul,smul_eq_mul,
      isolate_column a b g m n _ _ j (fun _ h ↦ ⟨rfl,(powers_away n h i).2⟩),
      (pair_change m n j i).2.2.2]
    rfl

theorem on_monomials {H K : Sesqui (Poly p q r s)}
    (h : ∀ m n, H (mon m) (mon n) = K (mon m) (mon n)) : H = K := by
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  rw [expand u,expand v]
  simp only [map_sum,map_smul,map_smulₛₗ,LinearMap.sum_apply,LinearMap.smul_apply,h]

theorem gaussian_equation (t : Both p q) :
    raised (form a b g) j t =
    ∑ l, twist j (kernel g t l) • lowered (form a b g) j l := by
  apply on_monomials
  intro m n
  rw [raised_mon,Gaussian.recurrence _ (kernel_symm g),map_sum,mul_sum,
    LinearMap.sum_apply,LinearMap.sum_apply]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,lowered_mon,map_mul,map_mul,map_natCast]
  ring

end Upq.Oscillator.Grid
end
