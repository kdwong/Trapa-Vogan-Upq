import Upq.ShiftLevels

/-! # Projection in the larger angular coordinate -/

noncomputable section
open LinearMap Finset
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n m : ℕ} {L : Space n} {γ : Weight n} {i j : Fin n} {x : L.V} {t : ℝ}
variable (hij : i ≠ j) (ha : γ j ≤ γ i) (hl : L.Rational) (hx : L.String γ i j (m+1) x)
include hij ha hl hx

theorem shift_projection_succ (ht : 0 < t + diff γ i j / 2 + 1) :
    L.component i (L.defining.exchange (γ+box i) i j (t-1/2) (L.insertAt i x)) =
      L.exchange γ i j t x := by
  let b : ℂ := diff γ i j
  let w := (b+m+2) • L.insertAt i x + L.insertAt j (L.E i j x)
  let v := ((m:ℂ)+1) • L.insertAt i x - L.insertAt j (L.E i j x)
  have eq : (b+2*m+3) • L.insertAt i x = w+v := by unfold w v; module
  have hn : b+2*m+3 ≠ 0 := by
    have he : 0 < diff γ i j+2*m+3 := by omega
    unfold b
    exact_mod_cast he.ne'
  apply (smul_right_injective _ hn)
  dsimp only
  have eh := shift_high hij ha hl hx (t-1/2)
  have el := shift_low hij ha hl hx (t-1/2)
  dsimp only at eh el
  rw [← map_smul,← map_smul,eq,map_add,eh,el,
    hx.exchange]
  simp only [map_smul,map_add,map_sub,insert_apply,ite_true,if_neg hij.symm,add_zero,
    sub_zero,smul_smul,← add_smul]
  rw [mul_comm (scalar _ (m+1) (t-1/2) : ℂ),mul_comm (scalar _ m (t-1/2) : ℂ),
    shifted_average _ _ ht]

end Upq.Angular.Space
