import Upq.FlagCoordinates

/-! # Algebraic description of normalized induction from a complete isotropic flag -/

noncomputable section
open ClassicalFPP
namespace Upq
namespace Axes
variable {p n : ℕ} (a : Axes p n) {V : Type} [AddCommGroup V] [Module ℂ V]
    (E : Compact.Action p n V) (γ : Angular.Weight n)
    (ν : Fin n → ℝ) (σ : Equiv.Perm (Fin n))

def hol (p : ℕ) (i : Fin n) : ℝ := (γ i : ℝ)/2 + ν i + rho n (σ.symm i) + p/2
def anti (p : ℕ) (i : Fin n) : ℝ := (γ i : ℝ)/2 - ν i - rho n (σ.symm i) - p/2

/-- Differential of the inducing character including the half-modulus.
The left covariance is imposed at the identity, for all vectors. The
two relations involving the unpaired axes are multiplied by √2. -/
structure Differential (ev : V →ₗ[ℂ] ℂ) : Prop where
  xx : ∀ i v, ev (a.X E i i v) = (hol γ ν σ p i : ℂ) * ev v
  yy : ∀ i v, ev (a.Y E i i v) = (anti γ ν σ p i : ℂ) * ev v
  xy : ∀ i j v, ev (a.N E i j v) = 0
  xUpper : ∀ i j, σ.symm i < σ.symm j → ∀ v, ev (a.X E i j v) = 0
  yLower : ∀ i j, σ.symm j < σ.symm i → ∀ v, ev (a.Y E i j v) = 0
  xExtra : ∀ i k v, ev (E (.inl (a.upper i)) (.inl (a.extra k)) v +
    E (.inr i) (.inl (a.extra k)) v) = 0
  extraY : ∀ k j v, ev (E (.inl (a.extra k)) (.inl (a.upper j)) v -
    E (.inl (a.extra k)) (.inr j) v) = 0

end Axes

namespace UnitaryPair
variable {p n : ℕ} (G : UnitaryPair p n) (T : Representations.{0} G.pair)

/-- The upper invariant functions are taken in the compact algebraic
part of the induced representation. The inducing data are real, with
character z ↦ (z/|z|)^γ |z|^(2ν) on each paired axis. -/
structure Flag (γ : Angular.Weight n) (ν : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) where
  a : Axes p n
  ev : T.V →ₗ[ℂ] ℂ
  hc : T.IsHarishChandra
  compact : a.CompactInduction (G.units T) γ ev
  differential : a.Differential (G.units T) γ ν σ ev

end UnitaryPair
end Upq
