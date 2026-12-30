import Upq.SpectralMap

/-! # The normalized exchange factor (28)

The integer d is the absolute difference of the two angular characters.
Use the raising operator whose first weight entry is the larger one. -/

noncomputable section
open LinearMap Finset
open scoped InnerProductSpace
namespace Upq.Angular

def scalar (d l : ℕ) (x : ℝ) : ℝ :=
  ∏ k ∈ range l, (x - d/2 - (k+1)) / (x + d/2 + (k+1))

@[simp] theorem scalar_zero (d : ℕ) (x : ℝ) : scalar d 0 x = 1 := by simp [scalar]

theorem scalar_succ (d l : ℕ) (x : ℝ) :
    scalar d (l+1) x = scalar d l x * ((x-d/2-(l+1)) / (x+d/2+(l+1))) :=
  prod_range_succ _ _

def level (d l : ℕ) : ℕ := l * (d + l + 1)

theorem level_strict (d : ℕ) : StrictMono (level d) := by
  apply strictMono_nat_of_lt_succ
  intro l
  unfold level
  nlinarith

open Classical in
def eigenScalar (d : ℕ) (x t : ℝ) : ℝ :=
  if h : ∃ l : ℕ, t = (level d l : ℝ) then scalar d h.choose x else 0

theorem eigenScalar_at (d l : ℕ) (x : ℝ) :
    eigenScalar d x (level d l) = scalar d l x := by
  have h : ∃ j, (level d l : ℝ) = level d j := ⟨l,rfl⟩
  unfold eigenScalar
  rw [dif_pos h]
  have he : l = h.choose := (level_strict d).injective (by exact_mod_cast h.choose_spec)
  exact congrArg (fun j ↦ scalar d j x) he.symm

namespace Space
variable {n : ℕ} (L : Space n) (γ : Weight n) (i j : Fin n)

def diff := (γ i - γ j).natAbs

/-- The labels are kept fixed throughout each permutation. -/
def raise := if γ j ≤ γ i then L.E i j else L.E j i

def casimir := adjoint (L.raise γ i j) * L.raise γ i j

def exchange (x : ℝ) : Module.End ℂ L.V :=
  Hermitian.spectral (isSymmetric_adjoint_mul_self (L.raise γ i j))
    (eigenScalar (diff γ i j) x)

theorem exchange_apply (l : ℕ) (x : ℝ) (v : L.V)
    (hv : L.casimir γ i j v = ((level (diff γ i j) l : ℝ) : ℂ) • v) :
    L.exchange γ i j x v = (scalar (diff γ i j) l x : ℂ) • v := by
  rw [← eigenScalar_at]
  exact Hermitian.spectral_eigen (isSymmetric_adjoint_mul_self (L.raise γ i j))
    (eigenScalar (diff γ i j) x) hv

theorem exchange_fixed (x : ℝ) (v : L.V) (hv : L.raise γ i j v = 0) :
    L.exchange γ i j x v = v := by
  have h : L.casimir γ i j v = ((level (diff γ i j) 0 : ℝ) : ℂ) • v := by
    simp [casimir,level,hv]
  simpa using L.exchange_apply γ i j 0 x v h

end Space
end Upq.Angular
