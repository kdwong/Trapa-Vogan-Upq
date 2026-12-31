import Upq.Aq.RealWeights
import Upq.Aq.CompactWeightSum

/-! # The ordinary character of a finite-dimensional inducing module -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

abbrev residualSpace (p : ℕ) (x : AllSlots q h → ℤ) :=
  typeOf h (enum (remaining p x))

theorem residual_simple (hx : Antitone (remaining p x)) :
    (residualSpace p x).Simple (remaining p x) := by
  simpa only [domRow.exact hx] using CompactWeights.simple h (enum (remaining p x))

def fill (x : AllSlots q h → ℤ) (a : Weight h) : AllSlots q h → ℤ :=
  Sum.elim (fun i ↦ x (.inl i)) a

def fibreCharacter (p : ℕ) (σ : Perm (Fin q)) (x : AllSlots q h → ℤ) : RingOf (AllSlots q h) :=
  ∑ a ∈ CompactWeights.box h (enum (remaining p x)),
    AddMonoidAlgebra.single (fill (raw p σ x) a)
      (Module.finrank ℂ ((residualSpace p x).weight a) : ℤ)

theorem residual_support (p : ℕ) (x : AllSlots q h → ℤ) (a : Weight h)
    (h : CompactCharacter.degree (residualSpace p x) a ≠ 0) :
    a ∈ CompactWeights.box _ (enum (remaining p x)) :=
  in_box ((enum_card _).trans (Fintype.card_fin _)) a (by
    rw [← CompactWeights.multiplicity]; exact h)

theorem fibre_weights (p : ℕ) (σ : Perm (Fin q)) (x : AllSlots q h → ℤ)
    (A : AllSlots q h → Module.End ℂ (residualSpace p x).V)
    (hv : ∀ a v, v ∈ (residualSpace p x).weight a →
      ∀ i, A i v = (fill (raw p σ x) a i : ℂ) • v) :
    IsCharacter A (fibreCharacter p σ x) :=
  compact_weights (CompactWeights.simple _ _).rational (residual_support p x) (fill (raw p σ x))
    A (LinearEquiv.refl ℂ _) hv

end Upq.Aq.Pf.Isotropic
end
