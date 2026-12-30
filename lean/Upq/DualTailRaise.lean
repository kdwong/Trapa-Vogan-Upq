import Upq.DualTailLower
import Upq.LastParameters

/-! # Raising into the zeroth coordinate of the dual polynomial -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Space
namespace HeadMap
variable (F : L.HeadMap M b) (hm : M.Rational)

theorem raise_component (i : Fin n) {w : (L.power (d+1)).V}
    (hs : L.Signed (d := d+1) 1 w) :
    M.E 0 i.succ (F.layer.φ hm (d+1) w) = (↑(d+1:ℕ):ℂ) •
      F.layer.φ hm d ((L.power d).component i ((L.power d).K b w)) := by
  have e := congrArg ((M.omitAt 0).component i) (F.tail_expand hm w)
  rw [M.expansion_apply,M.remainder_apply,Fin.zero_succAbove,F.tail_old hm,
    hs.transfer,map_smul,map_smul,map_smul] at e
  exact e

theorem oldLift_raise {q : (L.carried (d+1)).V} (hs : L.contragredient.Signed (d := d+1) 1 q) :
    M.raiseFromTail (F.oldLift hm (d+1) q) = F.layer.φ hm d (L.traceLift d b q) := by
  rw [M.raiseFromTail_apply,traceLift,LinearMap.smul_apply,comp_apply,traceK_apply,map_smul,
    map_sum,Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  rw [F.oldLift_apply hm,F.raise_component hm i (hs.slice i),dualSlice_swap]

end HeadMap
end Space
end Upq.Angular
