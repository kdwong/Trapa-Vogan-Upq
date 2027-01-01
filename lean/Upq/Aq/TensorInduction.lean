import Upq.Aq.TensorReciprocity

/-! # The exterior tensor identity for principal series -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

variable {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]

variable {a : Axial p q h} {D : Units q h V} {R : Units q h U}
  {M N : Representations.{0} G.pair} {E : Compact.Action p q W}

open Representations TensorProduct

namespace Transfer
variable (T : Representations.{0} G.pair) [FiniteDimensional ℂ T.V]
local notation "𝔻" => Module.Dual ℂ T.V
local notation "𝔗" => ambientTensor T

/-- Tensoring with a finite-dimensional representation commutes with
induction. Here the finite factor is written as the dual of T. -/
theorem tensor (H : Induced a σ D M) :
    Nonempty (Induced a σ (together D (dualUnits T a)) ((𝔗).obj M)) := by
  refine ⟨H.ev.rTensor 𝔻,?_,fun _ _ _ _ _ ↦ reciprocity T H⟩
  intro i j hij z
  change M.V ⊗[ℂ] 𝔻 at z
  change H.ev.rTensor 𝔻 (together (a.units G M) (dualUnits T a) i j z) =
    together D (dualUnits T a) i j (H.ev.rTensor 𝔻 z)
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul v w =>
    rw [together_apply,map_add,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul,together_apply,H.covariant i j hij]

end Transfer

end Upq.Aq.Pf.Isotropic
end
