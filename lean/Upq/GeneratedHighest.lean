import Upq.BlockHighest

/-! # The highest equations for an ordered selection of a chain -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {n : ℕ} {A : Order n} {D : Rows} {L M : Space n}
variable {g : ℕ} {a b : ℤ} {u v : Weight n} {x : L.Bundle} {i j p q : Fin n}


theorem opposite_equal {γ : Weight n} {w : L.V} (hl : L.Rational) (hw : w ∈ L.weight γ)
    (he : γ i = γ j) (hz : L.E i j w = 0) : L.E j i w = 0 := by
  have hh := hl.bracket i j j i w
  rw [hz,map_zero,sub_zero,if_pos rfl,if_pos rfl,hw,hw,he,sub_self] at hh
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp (by rw [hl.hermitian,hh,inner_zero_right])

theorem highest_le {γ : Weight n} {w : L.V} (hl : L.Simple γ) (hw : w ∈ L.weight γ)
    (hne : i ≠ j) (he : γ j ≤ γ i) : L.E i j w = 0 := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact hl.kill_highest hw _ _ h
  · exact opposite_equal hl.rational hw (le_antisymm he (hl.dominant h.le))
      (hl.kill_highest hw _ _ h)

def orderedBlock (A : Order n) (g : ℕ) : Prop :=
  ∀ i j, A.initialLabel g j → A.earlier i j → A.γ j ≤ A.γ i

theorem SignedMap.generated_highest {σ : Perm (Fin n)} (X : A.SignedMap σ u v)
    (he : A.Endpoints u v) (hu : (A.reorder σ).successive g u a)
    (hb : (A.reorder σ).orderedBlock g) {w : L.V} (h : A.Generated L w) :
    (A.reorder σ).blockHighest g L (X.f L w) := by
  induction h with
  | zero => intro i j _ _; rw [map_zero,map_zero]
  | add _ _ hw hz =>
    intro i j hj hij
    rw [map_add,map_add,hw i j hj hij,hz i j hj hij,zero_add]
  | smul c _ hw =>
    intro i j hj hij
    rw [map_smul,map_smul,hw i j hj hij,smul_zero]
  | lowest hl hw =>
    rw [X.fixes hl.rational _ hw (hl.kill_highest hw)]
    intro i j hj hij
    exact highest_le hl hw (σ.symm.injective.ne_iff.mp (ne_of_lt hij)) (hb i j hj hij)
  | natural hl hm f hf _ hw =>
    intro i j hj hij
    rw [X.natural hl hm f hf,hf,hw i j hj hij,map_zero]
  | auxiliary hl z hx hw =>
    rw [X.polynomial hl _ hx.weight]
    exact highest_oriented hl hu (by rw [he.sum]; exact X.weight hl.defining _ hx.weight) hw z

end Upq.Angular.Order
