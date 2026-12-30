import Upq.Aq.Coefficients

/-! # Operators commuting with the upper compact algebra -/

noncomputable section
open ClassicalFPP
namespace Upq.Aq
open Upq.Kernel
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

def Commutes (u : UEA p q) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : UEA p q →ₐ[ℂ] Module.End ℂ V)
    (a b : Fin p), commutator (units ρ (.inl a) (.inl b)) (ρ u) = 0

def entryD (p : ℕ) (i j : Fin q) : UEA p q := e (.inr i) (.inr j)

def entryP (p : ℕ) (z : ℝ) (i j : Fin q) : UEA p q :=
  let s := ((offset p q - z : ℝ) : ℂ)
  (if i = j then (s * (s - p)) • (1 : UEA p q) else 0) +
    s • entryD p i j - ∑ k : Fin p, e (.inr i) (.inl k) * e (.inl k) (.inr j)

theorem map_entryD (ρ : UEA p q →ₐ[ℂ] Module.End ℂ V) (i j : Fin q) :
    ρ (entryD p i j) = Axes.D (units ρ) i j := rfl

theorem map_entryP (ρ : UEA p q →ₐ[ℂ] Module.End ℂ V) (z : ℝ) (i j : Fin q) :
    ρ (entryP p z i j) = Aux.P (units ρ) z i j := by
  simp only [entryP,Aux.P,quad,CB,map_sub,map_add,map_entryD,map_smul,map_sum,map_mul]
  split <;> simp [units]

theorem commutes_D (p : ℕ) (i j : Fin q) : Commutes (entryD p i j) := by
  intro V _ _ ρ a b
  rw [map_entryD,Axes.D,unit_bracket (units_bracket ρ)]
  simp

theorem commutes_P (p : ℕ) (z : ℝ) (i j : Fin q) : Commutes (entryP p z i j) := by
  intro V _ _ ρ a b
  rw [map_entryP]
  exact quad_upper (units_bracket ρ) _ _ _ _ _

end Upq.Aq
