import Upq.Principal
import Upq.Word
import Upq.Centralizer

/-! # Lifting the two chains by products of T₁,J₁ and T₂,J₂ -/

noncomputable section
namespace Upq.Datum
open Upq.Kernel TensorPair Upq.Compact
variable {D : Datum} {δ : D.Weight} {v : D.ArraySpace} {n m : ℕ}

abbrev MatrixFn (D : Datum) := Kernel.Mat D.p D.q → Kernel.Mat D.p D.q → Kernel.Mat D.p D.q

def Lifts (D : Datum) (v : D.ArraySpace) (n : ℕ) (F : D.MatrixFn) : Prop :=
  ∃ B : Kernel.Array D.p D.q, Invariant B ∧ PBW.Filtered n B ∧
    (∀ X Z, act (PBW.top n B X) Z = F X Z) ∧
    ∀ x ∈ cyclic D.unitAction v, evaluate D.envelopingAction B x ∈ cyclic D.unitAction v


theorem Lifts.comp {F G : D.MatrixFn} (hf : D.Lifts v n F) (hg : D.Lifts v m G) :
    D.Lifts v (n+m) (fun X Z ↦ F X (G X Z)) := by
  obtain ⟨A,ha,hA,he,hv⟩ := hf
  obtain ⟨B,hb,hB,hf,hw⟩ := hg
  refine ⟨product A B, ha.mul hb, hA.mul hB, ?_, ?_⟩
  · intro X Z
    rw [hA.top_product hB, act_product, hf, he]
  · intro x hx
    rw [evaluate_product, Module.End.mul_apply]
    exact hv _ (hw x hx)


theorem lift_identity (v : D.ArraySpace) : D.Lifts v 0 (fun _ Z ↦ Z) := by
  have h : Centralizes (1 : UEA D.p D.q) := by
    intro a b _
    rw [ad_apply, one_mul, mul_one, sub_self]
  refine ⟨scalar 1, invariant_scalar h, PBW.filtered_scalar PBW.one_mem, ?_, ?_⟩
  · intro X Z
    rw [PBW.top_scalar, PBW.one_symbol, act_scalar, one_smul]
  · intro x hx
    have he : evaluate D.envelopingAction (scalar 1) x = x := by
      funext i j
      rw [scalar_evaluation, map_one, Module.End.one_apply]
    rwa [he]

theorem lift_contract (hδ : highest D.unitAction δ = ⊥) (hv : v ∈ D.tensorHighest δ) :
    D.Lifts v 0 (fun _ Z ↦ Matrix.trace Z • 1) := by
  refine ⟨contraction _ _, invariant_contraction, PBW.filtered_contract, ?_, ?_⟩
  · intro X Z
    rw [PBW.top_contract, act_contraction]
  · intro x hx
    rw [contraction_evaluation, trace_zero hδ (cyclic_le D.matrix_units hv hx)]
    exact Submodule.zero_mem _

theorem lift_both (hδ : highest D.unitAction δ = ⊥) (hv : v ∈ D.tensorHighest δ)
    {A : Mat D.p D.q → Mat D.p D.q} (ha : Word n A) :
    D.Lifts v n (fun X Z ↦ A X * Z) ∧ D.Lifts v n (fun X Z ↦ Z * A X) := by
  induction ha with
  | one => simp only [one_mul, mul_one]; exact ⟨lift_identity v, lift_identity v⟩
  | row =>
    constructor
    · refine ⟨second (diagonal sign), invariant_second_sign, PBW.filtered_second PBW.diagonal_mem,
        ?_, ?_⟩
      · intro X Z
        rw [PBW.top_second, PBW.diagonal_symbol, act_second]
      · intro x hx
        rw [second_diagonal]
        exact second_preserves D.matrix_units hδ hv (Algebra.subset_adjoin (by simp)) hx
    · refine ⟨first (diagonal sign), invariant_first_sign, PBW.filtered_first PBW.diagonal_mem,
        ?_, ?_⟩
      · intro X Z
        rw [PBW.top_first, PBW.diagonal_symbol, act_first]
      · intro x hx
        rw [first_diagonal]
        exact first_preserves (Algebra.subset_adjoin (by simp)) hx
  | letter =>
    constructor
    · refine ⟨second e, invariant_second, PBW.filtered_second PBW.unit, ?_, ?_⟩
      · intro X Z
        simp only [PBW.top_second, PBW.unit_symbol, act_second]
      · intro x hx
        rw [second_evaluation]
        change right (units D.envelopingAction) x ∈ _
        rw [D.units_action]
        exact second_preserves D.matrix_units hδ hv (Algebra.subset_adjoin (by simp)) hx
    · refine ⟨first e, invariant_first, PBW.filtered_first PBW.unit, ?_, ?_⟩
      · intro X Z
        simp only [PBW.top_first, PBW.unit_symbol, act_first]
      · intro x hx
        rw [first_evaluation]
        change left (units D.envelopingAction) x ∈ _
        rw [D.units_action]
        exact first_preserves (Algebra.subset_adjoin (by simp)) hx
  | @mul n m A B ha hb ia ib =>
    constructor
    · simpa only [Matrix.mul_assoc] using ia.1.comp ib.1
    · simpa only [Matrix.mul_assoc, Nat.add_comm m n] using ib.2.comp ia.2

end Upq.Datum
