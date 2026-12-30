import Upq.EndpointBlocks
import Upq.SymmetricImage
import Upq.TopComponent

/-! # Lifting the old components to the partially symmetric tensor space -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space Hermitian
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}
    {A : Order n} {D : Rows} {x : Row}

namespace Space

theorem old_box (η : Weight n) (b : ℤ) (i : Fin n) :
    frontWeight (η-box i) b = frontWeight η b - box i.succ := by
  funext j
  induction j using Fin.cases <;> simp [box,(Fin.succ_ne_zero i).symm]

theorem later_component (i j : Fin d) (k : Fin n) (w : (L.power (d+1)).V) :
    (L.power d).component k (L.shuffle (swap i.succ j.succ) w) =
      L.shuffle (swap i j) ((L.power d).component k w) := by
  apply L.entries_ext
  intro a
  rw [← entry_cons,entry_shuffle,cons_swap,entry_cons,entry_shuffle]

theorem tail_of_components {w : (L.power (d+1)).V}
    (hw : ∀ i, (L.power d).component i w ∈ L.symWeight d (η-box i)) :
    w ∈ L.tailWeight d η := by
  refine ⟨((L.power d).defining_weight _ _).mpr (fun i ↦ (hw i).1),fun i j hij ↦ ?_⟩
  apply (L.power d).bundle_ext
  intro k
  rw [later_component]
  simpa only [Complex.ofReal_one,one_smul] using (hw k).2 i j hij

theorem HeadMap.tail_weight (F : L.HeadMap M b) (hm : M.Rational)
    {w : (L.power (d+1)).V} (hw : w ∈ L.tailWeight d η) :
    F.tailLift hm d w ∈ M.defining.weight (frontWeight η (b-d)) :=
  (F.levelMap hm d).next.weight hw.1

theorem HeadFace.tail_preimage (F : L.HeadFace M b) {δ : Weight n} (hl : L.Simple δ)
    (hm : M.Simple (frontWeight δ b)) {v : M.Bundle}
    (hv : v ∈ M.defining.weight (frontWeight η (b-d))) :
    ∃ w ∈ L.tailWeight d η, M.remainder 0 (F.toHeadMap.tailLift hm.rational d w) =
      M.remainder 0 v := by
  have hi (i : Fin n) : M.component i.succ v ∈ M.weight (frontWeight (η-box i) (b-d)) := by
    rw [old_box]
    exact (M.defining_weight _ _).mp hv i.succ
  choose y hy he using fun i ↦ F.sym_preimage hl hm (hi i)
  let w : (L.power d).Bundle := WithLp.toLp 2 y
  refine ⟨w,tail_of_components (L := L) (d := d) (w := w) hy,?_⟩
  apply (M.omitAt 0).bundle_ext
  intro i
  rw [M.remainder_apply,M.remainder_apply,Fin.zero_succAbove,F.toHeadMap.tail_old hm.rational]
  exact he i

end Space
end Upq.Angular
