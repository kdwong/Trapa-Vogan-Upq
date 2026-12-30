import Upq.ContractionMap

/-! # Lowering from a highest face and its two commutator identities -/

noncomputable section
open LinearMap Finset
namespace Upq.Angular
variable {a : ℕ} {U : Type} [AddCommGroup U] [Module ℂ U]

/-- The block action, its distinguished diagonal and the opposite root vectors. -/
structure RootBlock (a : ℕ) (U : Type) [AddCommGroup U] [Module ℂ U] where
  T : Fin a → Fin a → Module.End ℂ U
  H : Module.End ℂ U
  down : Fin a → Module.End ℂ U
  up : Fin a → Module.End ℂ U

namespace RootBlock
variable (B : RootBlock a U)

structure Relations : Prop where
  equiv : ∀ i j k u, B.T i j (B.down k u) =
    (if j = k then B.down i u else 0) + B.down k (B.T i j u)
  step : ∀ k u, B.H (B.down k u) = B.down k (B.H u) - B.down k u
  bracket : ∀ i j u, B.up i (B.down j u) =
    (if i = j then B.H u else 0) - B.T j i u + B.down j (B.up i u)

variable {B} (h : B.Relations) {L : Space a} {f : L.V →ₗ[ℂ] U} {c : ℤ}
include h

theorem Relations.tensor (hf : f ∈ L.intertwiners B.T) :
    L.contraction B.down f ∈ L.defining.intertwiners B.T := by
  rintro ⟨i,j⟩ p
  exact (Space.contraction_equiv _ i j (fun k u ↦ by rw [h.equiv,← hf (i,j)]) p).symm

theorem Relations.level (hf : ∀ u, B.H (f u) = (c:ℂ) • f u) (p : L.Bundle) :
    B.H (L.contraction B.down f p) = ((c-1:ℤ):ℂ) • L.contraction B.down f p := by
  rw [L.contraction_sum,map_sum,smul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [h.step,hf,map_smul,Int.cast_sub,Int.cast_one,sub_smul,one_smul]

theorem Relations.raise (hf : f ∈ L.intertwiners B.T)
    (hk : ∀ u, B.H (f u) = (c:ℂ) • f u) (hu : ∀ i u, B.up i (f u) = 0)
    (i) (p : L.Bundle) :
    B.up i (L.contraction B.down f p) = f (L.component i (L.K c p)) := by
  apply Space.contraction_raise
  intro j u
  rw [h.bracket,hk,← hf (j,i),hu,map_zero,add_zero]

end RootBlock
end Upq.Angular
