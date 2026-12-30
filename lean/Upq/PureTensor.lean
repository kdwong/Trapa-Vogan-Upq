import Upq.TensorPermutation
import Upq.TensorColumn

/-! # Elementary tensors and their coordinates -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} (L : Space n)

def elementary : {d : ℕ} → Indices d n → L.V →ₗ[ℂ] (L.power d).V
  | 0,_ => LinearMap.id
  | d+1,a => (L.power d).insertAt (a 0) ∘ₗ elementary (Fin.tail a)

theorem elementary_next (a : Indices (d+1) n) (v : L.V) :
    L.elementary a v = (L.power d).insertAt (a 0) (L.elementary (Fin.tail a) v) := rfl

theorem elementary_inner (x : (L.power d).V) (a : Indices d n) (v : L.V) :
    ⟪x,L.elementary a v⟫_ℂ = ⟪L.entry a x,v⟫_ℂ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [elementary_next,insert_inner,ih,entry_next]

theorem elementary_ext {x y : (L.power d).V}
    (h : ∀ a v, ⟪x,L.elementary a v⟫_ℂ = ⟪y,L.elementary a v⟫_ℂ) : x = y := by
  apply L.entries_ext
  intro a
  apply ext_inner_right ℂ
  intro v
  rw [← elementary_inner,← elementary_inner,h]

theorem shuffle_adjoint (σ : Perm (Fin d)) (x y : (L.power d).V) :
    ⟪L.shuffle σ x,y⟫_ℂ = ⟪x,L.shuffle σ⁻¹ y⟫_ℂ := by
  rw [← L.shuffle_inner σ x (L.shuffle σ⁻¹ y),shuffle_product,mul_inv_cancel,shuffle_one]

theorem shuffle_elementary (σ : Perm (Fin d)) (a : Indices d n) (v : L.V) :
    L.shuffle σ (L.elementary a v) = L.elementary (a ∘ (σ⁻¹ : Perm (Fin d))) v := by
  apply ext_inner_left ℂ
  intro x
  have h := L.shuffle_adjoint σ⁻¹ x (L.elementary a v)
  rw [inv_inv] at h
  rw [← h,elementary_inner,elementary_inner,entry_shuffle]

end Upq.Angular.Space
