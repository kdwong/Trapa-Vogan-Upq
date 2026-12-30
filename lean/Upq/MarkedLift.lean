import Upq.WordLift
import Upq.TraceCases

/-! # The two possible lifts of a product of traces

The unmarked cycles act first, by the centralizer on the initial line.
In the second case the contraction lies between the two chains. -/

noncomputable section
namespace Upq.Datum
open Upq.Kernel TensorPair Upq.Compact
variable {D : Datum} {δ : D.Weight} {v : D.ArraySpace} {n m : ℕ}

def Realized (D : Datum) (v : D.ArraySpace) (n : ℕ)
    (F : Triple D.p D.q ℂ) : Prop :=
  ∃ B : Kernel.Array D.p D.q, Invariant B ∧ PBW.Filtered n B ∧
    marked (PBW.top n B) = F ∧ evaluate D.envelopingAction B v ∈ cyclic D.unitAction v

theorem realize_product (hv : v ∈ D.component δ D.τ) (hv0 : v ≠ 0)
    (hl : Module.finrank ℂ (D.component δ D.τ) = 1)
    {f : Mat D.p D.q → ℂ} (hf : Closed m f)
    {H : D.MatrixFn} (hh : D.Lifts v n H)
    {F : Triple D.p D.q ℂ}
    (he : ∀ X Y Z, Matrix.trace (Y * H X (f X • Z)) = F X Y Z) :
    D.Realized v (n+m) F := by
  obtain ⟨u,hu,hc,hs⟩ := PBW.symmetrize hf.homogeneous hf.fixed
  obtain ⟨A,ha,hA,ht,hw⟩ := hh
  have hu' := PBW.filtered_scalar hu
  refine ⟨product A (scalar u), ha.mul (invariant_scalar hc), hA.mul hu', ?_, ?_⟩
  · funext X Y Z
    rw [marked, hA.top_product hu', act_product, ht, PBW.top_scalar, act_scalar, hs, he]
  · rw [evaluate_product, Module.End.mul_apply]
    exact hw _ (D.centralizer_on_line hv hv0 hl hc)

theorem realize_normal (hδ : highest D.unitAction δ = ⊥)
    (hv : v ∈ D.component δ D.τ) (hv0 : v ≠ 0)
    (hl : Module.finrank ℂ (D.component δ D.τ) = 1)
    {F : Triple D.p D.q ℂ} (hf : Normal n 1 1 F) : D.Realized v n F := by
  cases hf with
  | @joined d i j f A B hf ha hb =>
    have hi := (lift_both hδ hv.1 ha).1
    have hj := (lift_both hδ hv.1 hb).2
    rw [show d+i+j = i+j+d by omega]
    refine realize_product hv hv0 hl hf (hi.comp hj) ?_
    intro X Y Z
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_assoc]
  | @apart d i j f A B hf ha hb =>
    have hi := (lift_both hδ hv.1 ha).1
    have hj := (lift_both hδ hv.1 hb).2
    have hc := lift_contract hδ hv.1
    rw [show d+i+j = i+(0+j)+d by omega]
    refine realize_product hv hv0 hl hf (hi.comp (hc.comp hj)) ?_
    intro X Y Z
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_one]
    ring

end Upq.Datum
