import Upq.FallingAlternation
import Mathlib.GroupTheory.Perm.Sign

/-! # The alternating volume tensor -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {m n d : ℕ} {L : Space n} {x : (L.power d).V}

def parity (σ : Perm (Fin d)) : ℂ := ((σ.sign : ℤ):ℂ)

theorem parity_mul (σ τ : Perm (Fin d)) : parity (σ * τ) = parity σ * parity τ := by
  simp [parity]

@[simp] theorem parity_one : parity (1 : Perm (Fin d)) = 1 := by simp [parity]

theorem parity_swap {i j : Fin d} (h : i ≠ j) : parity (swap i j) = -1 := by
  simp [parity,Perm.sign_swap h]

theorem parity_cases (σ : Perm (Fin d)) : parity σ = 1 ∨ parity σ = -1 := by
  induction σ using Perm.swap_induction_on with
  | one => exact Or.inl parity_one
  | swap_mul τ i j hij ih =>
    rw [parity_mul,parity_swap hij]
    rcases ih with h|h <;> simp [h]

open scoped Classical in
def volume (a : Indices n n) : ℂ :=
  if h : Function.Bijective a then parity (Equiv.ofBijective a h) else 0

theorem volume_perm (σ : Perm (Fin n)) : volume (n := n) σ = parity σ := by
  rw [volume,dif_pos σ.bijective]
  exact congrArg parity (Equiv.ext fun _ ↦ rfl)

@[simp] theorem volume_id : volume (n := n) _root_.id = 1 := (volume_perm 1).trans parity_one

theorem volume_zero {a : Indices n n} (h : ¬Function.Injective a) : volume a = 0 := by
  rw [volume,dif_neg (fun he ↦ h he.1)]

theorem volume_comp (a : Indices n n) (σ : Perm (Fin n)) :
    volume (a ∘ σ) = parity σ * volume a := by
  by_cases h : Function.Bijective a
  · let τ := Equiv.ofBijective a h
    change volume (n := n) (τ * σ : Perm (Fin n)) = parity σ * volume (n := n) τ
    rw [volume_perm,volume_perm,parity_mul,mul_comm]
  · rw [volume,dif_neg (mt (Function.Bijective.of_comp_iff _ σ.bijective).mp h),
      volume,dif_neg h,mul_zero]

theorem volume_swap (a : Indices n n) {i j : Fin n} (h : i ≠ j) :
    volume (a ∘ swap i j) = - volume a := by rw [volume_comp,parity_swap h,neg_one_mul]

end Upq.Angular.Space
