import Upq.VolumeEntry

/-! # Infinitesimal determinant action on the volume tensor -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {m n d : ℕ} {L : Space n} {x : (L.power d).V}
variable (L)

def volumeMap : L.V →ₗ[ℂ] (L.power n).V := L.fill (fun a ↦ volume a • LinearMap.id)

theorem volume_entry (a : Indices n n) (v : L.V) :
    L.entry a (L.volumeMap v) = volume a • v := by rw [volumeMap,entry_fill]; rfl

theorem volume_signed (v : L.V) : L.Signed (d := n) (-1) (L.volumeMap v) := by
  intro i j h
  apply L.entries_ext
  intro a
  rw [map_smul,entry_shuffle,volume_entry,volume_entry,volume_swap a h]
  simp

theorem volume_update (i j : Fin n) :
    volume (Function.update _root_.id i j) = if i = j then 1 else 0 := by
  split
  · subst j
    rw [show Function.update _root_.id i i = _root_.id from Function.update_eq_self _ _,volume_id]
  · rename_i h
    apply volume_zero
    intro he
    apply h
    apply he
    rw [Function.update_self,Function.update_of_ne (Ne.symm h)]
    rfl

theorem Signed.units {L : Space n} {x : (L.power d).V} (h : L.Signed (d := d) (-1) x) (i j : Fin n) :
    L.Signed (d := d) (-1) ((L.power d).E i j x) := by
  intro k l hkl
  rw [← shuffle_equiv,← map_smul,h _ _ hkl]

theorem volume_action (i j : Fin n) (v : L.V) :
    (L.power n).E i j (L.volumeMap v) =
      L.volumeMap (L.E i j v + (if i = j then (1:ℂ) else 0) • v) := by
  refine ((L.volume_signed v).units i j).top_ext (L.volume_signed _) 1 ?_
  change L.entry _root_.id _ = L.entry _root_.id _
  rw [entry_unit,volume_entry,volume_entry,volume_id,one_smul,one_smul,
    sum_eq_single i,_root_.id_eq,if_pos rfl,volume_entry,volume_update]
  · intro k _ hk; exact if_neg hk.symm
  · simp

end Upq.Angular.Space
