import Upq.CofactorContinuous

/-! # The polynomial obtained by clearing the denominators in (36) -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order

def cleared (u : Weight n) (z : ℝ) (i : Fin n) : ℝ :=
  (∏ k ∈ Iio i, (z-u k-1)) * (∏ k ∈ Ioi i, (z-u k))

theorem clear_entry (hz : ∀ k, z ≠ (u k:ℝ)) (i : Fin n) :
    (∏ k, (z-u k)) * Angular.entry u z i = cleared u z i := by
  have he : Iic i ∪ Ioi i = univ := by ext; simp [le_or_gt]
  have hd : Disjoint (Iic i) (Ioi i) :=
    disjoint_left.mpr fun _ h g ↦ (mem_Ioi.mp g).not_ge (mem_Iic.mp h)
  have h₁ : (∏ k ∈ Iio i, (z-u k)) * (∏ k ∈ Iio i, (1-(z-u k)⁻¹)) =
      ∏ k ∈ Iio i, (z-u k-1) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun k _ ↦ ?_
    rw [mul_sub,mul_one,mul_inv_cancel₀ (sub_ne_zero.mpr (hz k))]
  rw [← he,prod_union hd,Iic_eq_cons_Iio,prod_cons,Angular.entry,cleared,← h₁]
  have h₂ := mul_inv_cancel₀ (sub_ne_zero.mpr (hz i))
  calc
    _ = ((z-u i) * (z-u i)⁻¹) * ((∏ k ∈ Iio i, (z-u k)) *
        (∏ k ∈ Iio i, (1-(z-u k)⁻¹))) * (∏ k ∈ Ioi i, (z-u k)) := by ring
    _ = _ := by rw [h₂,one_mul]

def minor (A : Order n) (z : ℝ) (i : Fin n) : ℝ :=
  cleared A.upperEnd z i * cleared A.lowerEnd z i

theorem Off.clear (hz : A.Off z) (i : Fin n) :
    A.delta z * (Angular.entry A.upperEnd z i * Angular.entry A.lowerEnd z i) = A.minor z i := by
  rw [delta,prod_mul_distrib,minor,← clear_entry hz.1,← clear_entry hz.2]
  ring

theorem minor_continuous (A : Order n) (i : Fin n) : Continuous fun t ↦ A.minor t i := by
  unfold minor cleared
  fun_prop

end Order
end Upq.Angular
