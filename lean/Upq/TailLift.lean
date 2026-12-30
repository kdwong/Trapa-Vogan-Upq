import Upq.LowerUpdate
import Upq.DerivedPower

/-! # The two maps into the tensor product with the defining representation -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η : Weight n} {b : ℤ}


theorem elementary_maps {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {f g : (L.power d).V →ₗ[ℂ] W}
    (h : ∀ a v, f (L.elementary a v) = g (L.elementary a v)) (w : (L.power d).V) :
    f w = g w := by
  apply ext_inner_left ℂ
  intro v
  rw [← adjoint_inner_left,← adjoint_inner_left]
  congr 1
  apply L.elementary_ext
  intro a x
  rw [adjoint_inner_left,adjoint_inner_left,h]

namespace HeadMap
variable (F : L.HeadMap M b) (hm : M.Rational)

def upper : L.HeadMap M.defining (b+1) where
  f := M.insertAt 0 ∘ₗ F.f
  old := by
    intro i j y
    rw [comp_apply,M.insert_action,F.old,if_neg (Fin.succ_ne_zero j),add_zero]
    rfl
  first := by
    intro y
    rw [comp_apply,M.insert_action,F.first,map_smul,if_pos rfl,Int.cast_add,Int.cast_one,
      add_smul,one_smul]
  cross := by
    intro i y
    rw [comp_apply,M.insert_action,F.cross,if_neg (Fin.succ_ne_zero i),map_zero,add_zero]

def levelMap (d : ℕ) : (L.power d).LayerMap M (b-d) :=
  ⟨F.layer.φ hm d,F.layer.φ_old hm d,F.layer.φ_first hm d⟩

def tailLift (d : ℕ) : (L.power (d+1)).V →ₗ[ℂ] M.Bundle := (F.levelMap hm d).into

theorem tail_zero (w : (L.power (d+1)).V) : M.component 0 (F.tailLift hm d w) = 0 :=
  (F.levelMap hm d).into_zero w

theorem tail_old (i : Fin n) (w : (L.power (d+1)).V) :
    M.component i.succ (F.tailLift hm d w) = F.layer.φ hm d ((L.power d).component i w) :=
  (F.levelMap hm d).into_old w i

theorem tail_elementary (a : Indices (d+1) n) (v : L.V) :
    F.tailLift hm d (L.elementary a v) =
      M.insertAt (a 0).succ (M.lowerWord (Fin.tail a) (F.f v)) := by
  apply M.bundle_ext
  intro k
  cases k using Fin.cases with
  | zero => rw [F.tail_zero,M.insert_apply,if_neg (Fin.succ_ne_zero _)]
  | succ j =>
    rw [F.tail_old,L.elementary_next,insert_apply,M.insert_apply]
    simp only [Fin.succ_inj]
    split
    · exact F.layer.φ_elementary hm _ v
    · rw [map_zero]

end HeadMap
end Upq.Angular.Space
