import Upq.SpanLift
import Upq.Density

/-! # Proof of equation (4) and Lemma 2.1 -/

noncomputable section
namespace Upq.Datum
open Upq.Kernel TensorPair Upq.Compact
variable {D : Datum} {δ : D.Weight} {v : D.ArraySpace} {n : ℕ}

/-- Match the principal symbol by an invariant operator whose value
on the initial line belongs to the span of the two commuting algebras. -/
theorem match_symbol (hδ : highest D.unitAction δ = ⊥) (hv : v ∈ D.component δ D.τ)
    (hv0 : v ≠ 0) (hl : Module.finrank ℂ (D.component δ D.τ) = 1)
    {B : Kernel.Array D.p D.q} (hi : Invariant B) (hb : PBW.Filtered n B) :
    ∃ C : Kernel.Array D.p D.q, Invariant C ∧ PBW.Filtered n C ∧
      PBW.top n B = PBW.top n C ∧ evaluate D.envelopingAction C v ∈ cyclic D.unitAction v := by
  have hf := External.traceTheorem (PBW.top n B)
    (fun i j l k ↦ PBW.homogeneous (hb i j l k)) (PBW.covariant n hi hb)
  obtain ⟨C,hc,hC,he,hx⟩ := realize_span hδ hv hv0 hl hf
  exact ⟨C,hc,hC,marked_injective he.symm,hx⟩

theorem invariant_in_span (hδ : highest D.unitAction δ = ⊥) (hv : v ∈ D.component δ D.τ)
    (hv0 : v ≠ 0) (hl : Module.finrank ℂ (D.component δ D.τ) = 1)
    {B : Kernel.Array D.p D.q} (hi : Invariant B) (hb : PBW.Filtered n B) :
    evaluate D.envelopingAction B v ∈ cyclic D.unitAction v := by
  induction n generalizing B with
  | zero =>
    obtain ⟨C,_,hc,he,hx⟩ := match_symbol hδ hv hv0 hl hi hb
    rwa [hb.eq hc he]
  | succ n ih =>
    obtain ⟨C,hC,hc,he,hx⟩ := match_symbol hδ hv hv0 hl hi hb
    have hy := ih (hi.sub hC) (hb.drop hc he)
    rw [evaluate_sub, LinearMap.sub_apply] at hy
    exact sub_add_cancel (evaluate D.envelopingAction B v)
      (evaluate D.envelopingAction C v) ▸ Submodule.add_mem _ hy hx

/-- Equation (4). The opposite inclusion is TensorPair.cyclic_le. -/
theorem cyclicity : Cyclicity := by
  intro D δ i j hne he hδ v hv hn w hw
  have hv0 : v ≠ 0 := by intro hz; simp [hz] at hn
  obtain ⟨B,hB,hBw⟩ := D.invariant_density hv.1 hv0 hw
  obtain ⟨n,hb⟩ := PBW.exists_filtered B
  rw [← hBw]
  exact invariant_in_span (D.no_highest hδ) hv hv0 (D.component_line he hne) hB hb

/-- Lemma 2.1. Two independent transfers across the cut satisfy the
same nonnegativity conclusion as the first tests. -/
theorem double_transfer : DoubleTransfer := double_transfer_of_cyclicity cyclicity

end Upq.Datum
