import ClassicalFPP.BalancedTensorAdjunction
import Upq.CompactHighest

/-! # Generation and uniqueness for a simple compact module -/

noncomputable section
open LinearMap
namespace Upq.Angular.Space
variable {a : ℕ} {L : Space a} {δ : Weight a} {x : L.V}

variable {U : Type} [AddCommGroup U] [Module ℂ U]
    {E : Fin a → Fin a → Module.End ℂ U}

/-- FPP's intertwiner space for the two actions of the matrix units. -/
abbrev intertwiners (L : Space a) (E : Fin a → Fin a → Module.End ℂ U) :=
  ClassicalFPP.BalancedTensor.intertwiners (fun ij : Fin a × Fin a ↦ L.E ij.1 ij.2)
    (fun ij ↦ E ij.1 ij.2)

theorem Simple.morphism_ext (h : L.Simple δ) (hx : x ≠ 0) {f g : L.V →ₗ[ℂ] U}
    (hf : f ∈ L.intertwiners E) (hg : g ∈ L.intertwiners E) (he : f x = g x) : f = g := by
  have hs : L.Stable (LinearMap.eqLocus f g) :=
    fun i j u hu ↦ (hf (i,j) u).trans ((congrArg (E i j) hu).trans (hg (i,j) u).symm)
  exact LinearMap.ext (h.mem_stable hs hx he)

end Upq.Angular.Space
