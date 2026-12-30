import Upq.TailLift
import Upq.FirstLabel

/-! # Separating the first factor in the lowering map -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Space
namespace LayerMap
variable (F : L.LayerMap M b) (hm : M.Rational)

theorem φ_insert (i : Fin n) (w : (L.power d).V) :
    F.φ hm (d+1) ((L.power d).insertAt i w) = M.E i.succ 0 (F.φ hm d w) := by
  refine elementary_maps (L := L) (d := d)
    (f := F.φ hm (d+1) ∘ₗ (L.power d).insertAt i) (g := M.E i.succ 0 ∘ₗ F.φ hm d) ?_ w
  intro a v
  rw [comp_apply,comp_apply,← elementary_cons,φ_elementary,φ_elementary,lower_cons,Module.End.mul_apply]

theorem φ_front (w : (L.power (d+1)).V) :
    F.φ hm (d+1) w = ∑ i, M.E i.succ 0 (F.φ hm d ((L.power d).component i w)) := by
  conv_lhs => rw [← (L.power d).decompose w]
  rw [map_sum]
  exact sum_congr rfl fun i _ ↦ F.φ_insert hm i _

end LayerMap
end Space
end Upq.Angular
