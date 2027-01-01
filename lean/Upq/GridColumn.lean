import Upq.GridForm

/-! # Taylor coefficients in one signed column -/

noncomputable section
open MvPolynomial Finset ClassicalFPP
open scoped ComplexConjugate Classical
namespace Upq.Oscillator.Grid
open Upq.Compact Submodule
variable {p q r s : ℕ}
open Cartan
variable {a b : ℤ}

def twist (j : Index r s) : ℂ →+* ℂ :=
  if sign j = 1 then RingHom.id _ else starRingEnd ℂ

def pair (m n : Expo p q r s) (j : Index r s) :=
  Gaussian.joined (powers m j) (powers n j)

theorem factor_pair (g : RealGroup p q) (m n : Expo p q r s) (j : Index r s) :
    factor g m n j = twist j (Gaussian.moment (kernel g) (pair m n j)) := by
  unfold factor twist
  split <;> rfl

theorem pair_change (m n : Expo p q r s) (j : Index r s) (i : Index p q) :
    let e := Finsupp.single (i,j) 1
    (pair (m + e) n j = pair m n j + Finsupp.single (.inl i) 1) ∧
    (pair m (n + e) j = pair m n j + Finsupp.single (.inr i) 1) ∧
    (pair (m - e) n j = pair m n j - Finsupp.single (.inl i) 1) ∧
    (pair m (n - e) j = pair m n j - Finsupp.single (.inr i) 1) := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext (k|k) <;>
    simp [pair,Gaussian.left,Gaussian.right,powers,Finsupp.single_apply]

theorem powers_away (m : Expo p q r s) {j k : Index r s} (h : k ≠ j) (i : Index p q) :
    let e := Finsupp.single (i,j) 1
    powers (m + e) k = powers m k ∧ powers (m - e) k = powers m k := by
  constructor <;> funext t <;> simp [powers,Ne.symm h]

def remaining (a b : ℤ) (g : RealGroup p q) (m n : Expo p q r s) (j : Index r s) :=
  line a b r s g * ∏ k ∈ univ.erase j, factor g m n k

theorem isolate_column (a b : ℤ) (g : RealGroup p q) (m n m' n' : Expo p q r s)
    (j : Index r s) (h : ∀ k, k ≠ j → powers m' k = powers m k ∧ powers n' k = powers n k) :
    form a b g (mon m') (mon n') =
      remaining a b g m n j * twist j (Gaussian.moment (kernel g) (pair m' n' j)) := by
  rw [form_mon,← factor_pair,remaining,mul_assoc,mul_comm _ (factor g m' n' j),
    ← mul_prod_erase _ (factor g m' n') (mem_univ j)]
  refine congrArg (fun z ↦ line a b r s g * (factor g m' n' j * z)) (prod_congr rfl ?_)
  intro k hk
  obtain ⟨hm,hn⟩ := h _ (mem_erase.mp hk).1
  simp only [factor,hm,hn]

theorem mon_X (m : Expo p q r s) (i : Slot p q r s) :
    X i * mon m = mon (m + Finsupp.single i 1) := by
  rw [mon,mon,X,monomial_mul,one_mul,add_comm]

theorem mon_partial (m : Expo p q r s) (i : Slot p q r s) :
    pderiv i (mon m) = (m i : ℂ) • mon (m - Finsupp.single i 1) := by
  rw [mon,mon,pderiv_monomial,smul_monomial,smul_eq_mul,mul_one,one_mul]

end Upq.Oscillator.Grid
end
