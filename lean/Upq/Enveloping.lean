import Upq.Kernels

/-! # The universal enveloping algebra and its adjoint action -/

noncomputable section
open ClassicalFPP UniversalEnvelopingAlgebra
namespace Upq
attribute [local instance 100] LieRing.ofAssociativeRing

abbrev UEA (p q : ℕ) := UniversalEnvelopingAlgebra ℂ (UnitaryMatrixLie p q)

namespace Kernel
open TensorPair Upq.Compact
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

abbrev Array (p q : ℕ) := KernelSpace (Index p q) (UEA p q)

def e (i j : Index p q) : UEA p q := ι ℂ (unitMatrix i j)

def ad : Action p q (UEA p q) := fun i j ↦
  LinearMap.mulLeft ℂ (e i j) - LinearMap.mulRight ℂ (e i j)

@[simp] theorem ad_apply (i j : Index p q) (u : UEA p q) :
    ad i j u = e i j * u - u * e i j := rfl

def units (ρ : UEA p q →ₐ[ℂ] Module.End ℂ V) : Action p q V := fun i j ↦ ρ (e i j)

theorem units_bracket (ρ : UEA p q →ₐ[ℂ] Module.End ℂ V) : MatrixUnits (units ρ) :=
  matrix_units_of_action ((lift ℂ).symm ρ)

def Invariant (B : Array p q) : Prop :=
  ∀ a b, sign a = sign b → coupled (coupled ad) a b B = 0

def Centralizes (u : UEA p q) : Prop := ∀ a b, sign a = sign b → ad a b u = 0

end Kernel

namespace Datum

def envelopingAction (D : Datum) : UEA D.p D.q →ₐ[ℂ] Module.End ℂ D.X.V :=
  lift ℂ (D.G.coords.matrixAction D.X)

@[simp] theorem units_action (D : Datum) :
    Kernel.units D.envelopingAction = D.unitAction := by
  funext i j
  exact lift_ι_apply ℂ _ _

end Datum
end Upq
