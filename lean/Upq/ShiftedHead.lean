import Upq.LiftSum
import Upq.HeadPair

/-! # Injectivity of the shifted split Casimir at the maximal face -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}



theorem peel_injective {N : Space n} {f : L.Bundle →ₗ[ℂ] N.V} (hf : Function.Injective f) (d : ℕ) :
    Function.Injective (L.peel N f d) := by
  intro x y h
  apply L.entries_ext
  intro a
  have he := congrArg (N.entry (Fin.tail a)) h
  rw [peel_entry,peel_entry] at he
  have hh := congrArg (L.component (a 0)) (hf he)
  rw [column_apply,column_apply,Fin.cons_self_tail] at hh
  exact hh

namespace HeadFace
variable (F : L.HeadFace M b) (hm : M.Rational)
include F hm

theorem next_injective : Function.Injective (L.K (b+1)) := by
  apply ker_eq_bot.mp
  apply ker_eq_bot'.mpr
  intro p hp
  have he : L.K b p + p = 0 := by
    rw [K_apply,Int.cast_add,Int.cast_one,add_smul,one_smul,add_sub_right_comm,← K_apply] at hp
    exact hp
  have hh : F.pair p p = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp (by
    rw [F.pair_inner hm,← inner_add_left,he,inner_zero_left])
  apply L.bundle_ext
  intro i
  have hz := F.pair_succ p p i
  rw [hh,map_zero] at hz
  rw [map_zero]
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [← F.isometry,← hz,inner_zero_left]

theorem shift_injective (d : ℕ) : Function.Injective (L.shiftK b d) := by
  intro y z hz
  apply peel_injective (L := L) (N := L.defining) (f := L.K (b+1)) (F.next_injective hm) d
  rw [← shiftK_rebase,← shiftK_rebase,hz]

end HeadFace
end Upq.Angular.Space
