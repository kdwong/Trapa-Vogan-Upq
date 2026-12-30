import Upq.DualTailRaise
import Upq.LastComponents

/-! # The lowering map for the two-component presentation -/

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

def lastLift (d : ℕ) (p : (L.power d).V) (q : (L.carried (d+1)).V) : M.Bundle :=
  M.insertAt 0 (F.layer.φ hm d p) + F.dualLift hm (d+1) q

theorem lastLift_old (p : (L.power d).V) (q : (L.carried (d+1)).V) :
    M.remainder 0 (F.lastLift hm d p q) = F.oldLift hm (d+1) q := by
  apply (M.omitAt 0).bundle_ext
  intro i
  rw [lastLift,M.remainder_apply,Fin.zero_succAbove,map_add,insert_apply,
    if_neg (Fin.succ_ne_zero _).symm,zero_add,dualLift_old,oldLift_apply]

theorem lastLift_new (p : (L.power d).V) {q : (L.carried (d+1)).V}
    (hs : L.contragredient.Signed (d := d+1) 1 q) :
    M.component 0 (F.lastLift hm d p q) = F.layer.φ hm d (p-L.removePair d q) := by
  rw [lastLift,map_add,insert_apply,if_pos rfl,F.dualLift_new hm hs,map_sub,sub_eq_add_neg]

theorem lastLift_raised (p : (L.power d).V) {q : (L.carried (d+1)).V}
    (hs : L.contragredient.Signed (d := d+1) 1 q) (x : Row) (a : ℤ) :
    ((a:ℂ)+x.u) • M.component 0 (F.lastLift hm d p q) +
      M.raiseFromTail (M.remainder 0 (F.lastLift hm d p q)) =
    F.layer.φ hm d ((x.widthAt a:ℂ) • p + L.excessColumn d b (x.widthAt a) q) := by
  rw [F.lastLift_old hm,F.lastLift_new hm p hs,F.oldLift_raise hm hs,excess_apply,
    Row.width_cast,← map_smul,← map_add,smul_sub]
  congr 1
  abel

end HeadMap
end Space
end Upq.Angular
