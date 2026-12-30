import Upq.LowerSlice

/-! # The zeroth component of the dual lowering map -/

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

theorem dualLift_new {q : (L.carried (d+1)).V} (hs : L.contragredient.Signed (d := d+1) 1 q) :
    M.component 0 (F.dualLift hm (d+1) q) = -F.layer.φ hm d (L.removePair d q) := by
  induction d with
  | zero =>
    rw [F.dualLift_head hm,removePair,LinearMap.smul_apply,Nat.cast_one,one_smul]
    have he (i : Fin n) : M.E i.succ 0
        (M.component 0 (F.dualLift hm 0 ((L.carried 0).component i q))) = 0 := by
      rw [F.dualLift_zero,LayerMap.into_zero,map_zero]
    rw [sum_eq_zero (fun i _ ↦ he i),zero_sub]
  | succ d ih =>
    rw [F.dualLift_head hm]
    have he (i : Fin n) :
        M.E i.succ 0 (M.component 0 (F.dualLift hm (d+1) ((L.carried (d+1)).component i q))) =
        -(↑(d+1:ℕ):ℂ) • M.E i.succ 0
          (F.layer.φ hm d ((L.power d).component i (L.pairCap (d+1) q))) := by
      rw [ih (hs.component i),removePair,LinearMap.smul_apply,map_smul,map_neg,map_smul,
        cap_component hs,neg_smul]
    rw [sum_congr rfl (fun i _ ↦ he i),← Finset.smul_sum,← F.layer.φ_front hm,
      removePair,LinearMap.smul_apply,map_smul]
    push_cast
    module

end HeadMap
end Space
end Upq.Angular
