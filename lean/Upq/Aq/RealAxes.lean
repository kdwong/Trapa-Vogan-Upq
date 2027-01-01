import Upq.Aq.Arrays
import Upq.Aq.CoinducedAction
import Upq.Connected
import Upq.NormalizedFlag

/-! # The isotropic lines of a real minimal parabolic -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf

abbrev AllSlots (q h : ℕ) := Pos q ⊕ Fin h

namespace Isotropic
open Angular
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}

abbrev pos (i : Fin q) : AllSlots q h := .inl (.inl i)
abbrev neg (i : Fin q) : AllSlots q h := .inl (.inr i)
abbrev rest (i : Fin h) : AllSlots q h := .inr i
/-- The ordered isotropic lines, the residual space, and the opposite
lines in reverse order. The residual space occupies a single level. -/
def level (σ : Perm (Fin q)) : AllSlots q h → ℤ
  | .inl (.inl i) => (σ.symm i).val
  | .inl (.inr i) => 2*(q:ℤ) - (σ.symm i).val
  | .inr _ => q

variable {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]

abbrev Units (q h : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] :=
  AllSlots q h → AllSlots q h → Module.End ℂ V

namespace Fibre
variable {D : Units q h V} {E : Units q h U}


def Map (σ : Perm (Fin q)) (D : Units q h V) (E : Units q h U) (f : V →ₗ[ℂ] U) : Prop :=
  ∀ i j, level σ i ≤ level σ j → ∀ v, f (D i j v) = E i j (f v)

structure OnLevi (D : Units q h V) (E : Units q h U) (f : V →ₗ[ℂ] U) : Prop where
  lines : ∀ i v, f (D (.inl i) (.inl i) v) = E (.inl i) (.inl i) (f v)
  remaining : ∀ i j v, f (D (rest i) (rest j) v) = E (rest i) (rest j) (f v)

theorem Map.levi {f : V →ₗ[ℂ] U} (hf : Map σ D E f) : OnLevi D E f :=
  ⟨fun _ ↦ hf _ _ le_rfl,fun i j ↦ hf (rest i) (rest j) le_rfl⟩

end Fibre
end Isotropic
end Upq.Aq.Pf

end
