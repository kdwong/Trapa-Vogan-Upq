import Upq.PassageUp
import Upq.AllZero
import Upq.DerivedPower

/-! # Projection after a passage on the enlarged tensor space -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}

namespace Space
variable (M) (η) (b) (t) (w : List (Fin n))

def Z (d : ℕ) : (M.power d).V →ₗ[ℂ] M.V :=
  M.entry 0 ∘ₗ (M.power d).travel η b t w

theorem Z_apply (x : (M.power d).V) :
    M.Z η b t w d x = M.entry 0 ((M.power d).travel η b t w x) := rfl

theorem Z_zero (x : M.V) : M.Z η b t w 0 x = M.travel η b t w x := rfl

variable {M} (hm : M.Rational)
include hm

theorem Z_shuffle (σ : Perm (Fin d)) (x : (M.power d).V) :
    M.Z η b t w d (M.shuffle σ x) = M.Z η b t w d x := by
  rw [Z_apply,travel_equiv (hm.power d) (hm.power d) _ (M.shuffle_equiv σ),
    M.entry_shuffle,Z_apply]
  rfl

theorem Z_rebase (x : (M.power (d+1)).V) :
    M.component 0 (M.defining.Z η b t w d (M.rebase d x)) =
      M.Z η b t w (d+1) x := by
  have he := M.peel_equiv M.defining LinearMap.id (fun _ _ _ ↦ rfl) d
  rw [Z_apply,travel_equiv (hm.power (d+1)) (hm.defining.power d) (M.rebase d) he,
    rebase_entry,column_apply,Z_apply]
  have hz : (Fin.cons 0 (0 : Indices d (n+1)) : Indices (d+1) (n+1)) = 0 := by
    funext i
    induction i using Fin.cases <;> simp
  rw [hz]

variable {η b t w}
theorem Z_insert (ht : AdmissibleTravel η b t) (hw : w.Nodup)
    {x : (M.power d).V} (hx : x ∈ (M.power d).weight (frontWeight η b)) :
    M.Z η (b+1) (fun i ↦ t i-1/2) w (d+1) ((M.power d).insertAt 0 x) =
    M.Z η b t w d x := by
  have hv : (M.power d).insertAt 0 x ∈ (M.power d).defining.weight (frontWeight η (b+1)) := by
    rw [front_step]
    apply ((M.power d).defining_weight _ _).mpr
    intro i
    rw [insert_apply]
    split
    · subst i; simpa using hx
    · exact Submodule.zero_mem _
  have he := travel_projection (hm.power d) ht hw hv
    (fun i _ ↦ by rw [insert_apply,if_neg (Fin.succ_ne_zero _).symm])
  rw [insert_apply,if_pos rfl] at he
  exact congrArg (M.entry (0 : Indices d (n+1))) he

end Space
end Upq.Angular
