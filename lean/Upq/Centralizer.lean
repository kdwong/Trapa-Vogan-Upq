import Upq.Generators
import Upq.OrbitSupport

/-! # Action of the compact centralizer on the initial line -/

noncomputable section
namespace Upq.Datum
open Upq.Compact TensorPair Upq.Kernel

variable (D : Datum)

theorem centralizer_on_line {δ : D.Weight} {v : D.ArraySpace}
    (hv : v ∈ D.component δ D.τ) (hv0 : v ≠ 0)
    (hl : Module.finrank ℂ (D.component δ D.τ) = 1)
    {u : UEA D.p D.q} (hu : Centralizes u) :
    evaluate D.envelopingAction (scalar u) v ∈ cyclic D.unitAction v := by
  let w := evaluate D.envelopingAction (scalar u) v
  have hw : w ∈ D.component δ D.τ := by
    have hT := (invariant_scalar hu).intertwines D.envelopingAction
    have hU := hu.intertwines D.envelopingAction
    rw [D.units_action] at hT hU
    refine ⟨hT.map_highest hv.1,?_⟩
    intro i j
    change evaluate D.envelopingAction (scalar u) v i j ∈ D.G.space D.X D.τ
    rw [scalar_evaluation, D.space_eq]
    exact hU.map_isotype ((D.space_pure D.τ).2 (hv.2 i j))
  let z : D.component δ D.τ := ⟨v,hv⟩
  have hz : z ≠ 0 := fun h ↦ hv0 (congrArg Subtype.val h)
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' z hz).mp hl ⟨w,hw⟩
  have he : w = c • v := congrArg Subtype.val hc.symm
  change w ∈ cyclic D.unitAction v
  rw [he]
  exact Submodule.smul_mem _ c (self_mem_cyclic _ _)

end Upq.Datum
