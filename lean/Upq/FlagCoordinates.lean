import Upq.GeneralCompact
import Upq.LowerType

/-! # Paired and unpaired axes in the normalized principal series

The compact coordinates aᵢ and bᵢ are paired. In the isotropic coordinates
xᵢ = (aᵢ+bᵢ)/√2 and yᵢ = (aᵢ−bᵢ)/√2 the nilradical includes the xy block
and the blocks from the unpaired axes to x and from y to the unpaired axes. -/

noncomputable section
namespace Upq

abbrev Axes (p n : ℕ) := (Fin n ⊕ Fin (p-n)) ≃ Fin p

namespace Axes
variable {p n : ℕ} (a : Axes p n)
variable {V : Type} [AddCommGroup V] [Module ℂ V] (E : Compact.Action p n V)

abbrev upper (i : Fin n) : Fin p := a (.inl i)
abbrev extra (k : Fin (p-n)) : Fin p := a (.inr k)

abbrev H (i j : Fin n) := E (.inl (a.upper i)) (.inl (a.upper j))
abbrev B (i j : Fin n) := E (.inl (a.upper i)) (.inr j)
abbrev C (i j : Fin n) := E (.inr i) (.inl (a.upper j))
abbrev D (i j : Fin n) := E (.inr i) (.inr j)

def X (i j : Fin n) : Module.End ℂ V :=
  (2:ℂ)⁻¹ • (a.H E i j + a.B E i j + a.C E i j + D E i j)
def Y (i j : Fin n) : Module.End ℂ V :=
  (2:ℂ)⁻¹ • (a.H E i j - a.B E i j - a.C E i j + D E i j)
def N (i j : Fin n) : Module.End ℂ V :=
  (2:ℂ)⁻¹ • (a.H E i j - a.B E i j + a.C E i j - D E i j)

/-- Restriction of a functional to the compact Levi. -/
def Levi (γ : Angular.Weight n) (f : V →ₗ[ℂ] ℂ) : Prop :=
  (∀ i v, f (a.H E i i v + D E i i v) = (γ i : ℂ) * f v) ∧
  ∀ k l v, f (E (.inl (a.extra k)) (.inl (a.extra l)) v) = 0

/-- The compact induction characterized by its evaluation at the identity. -/
def CompactInduction (γ : Angular.Weight n) (ev : V →ₗ[ℂ] ℂ) : Prop :=
  a.Levi E γ ev ∧ ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (F : Compact.Action p n W), Compact.Rational F → ∀ f : W →ₗ[ℂ] ℂ, a.Levi F γ f →
    ∃! S : W →ₗ[ℂ] V, Compact.Intertwines F E S ∧ ev.comp S = f

end Axes
end Upq
