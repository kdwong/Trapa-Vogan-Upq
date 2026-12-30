import Upq.TensorTail

/-! # The polynomial in an arbitrary defining position -/

noncomputable section
open LinearMap Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
variable {n d : ℕ} (A : Order n) (L : Space n)

def position (i : Fin (d+1)) (z : ℝ) : Module.End ℂ (L.power (d+1)).V :=
  L.shuffle (swap 0 i) * A.P (L.power d) z * L.shuffle (swap 0 i)

theorem position_apply (i : Fin (d+1)) (z : ℝ) (x : (L.power (d+1)).V) :
    A.position L i z x = L.shuffle (swap 0 i) (A.P (L.power d) z (L.shuffle (swap 0 i) x)) := rfl

theorem position_first (z : ℝ) (x : (L.power (d+1)).V) :
    A.position L 0 z x = A.P (L.power d) z x := by
  rw [position_apply,show swap (0:Fin (d+1)) 0 = 1 from swap_self _,L.shuffle_one,L.shuffle_one]

theorem position_at (σ : Perm (Fin (d+1))) (z : ℝ) (x : (L.power (d+1)).V) :
    A.position L (σ 0) z (L.shuffle σ x) = L.shuffle σ (A.P (L.power d) z x) := by
  have he : (swap 0 (σ 0) * σ) 0 = 0 := by rw [Perm.mul_apply,swap_apply_right]
  rw [position_apply,L.shuffle_product,← L.shuffle_P he,L.shuffle_product,← mul_assoc,
    swap_mul_self,one_mul]

theorem position_shuffle (σ : Perm (Fin (d+1))) (i : Fin (d+1)) (z : ℝ)
    (x : (L.power (d+1)).V) :
    L.shuffle σ (A.position L i z x) = A.position L (σ i) z (L.shuffle σ x) := by
  have e := A.position_at L (σ * swap 0 i) z (L.shuffle (swap 0 i) x)
  rw [Perm.mul_apply,swap_apply_left,L.shuffle_product,mul_assoc,swap_mul_self,mul_one] at e
  rw [position_apply,L.shuffle_product,e]

/-- A map intertwining each factor intertwines their ordered products. -/
theorem map_prod_apply {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {F : Fin d → Module.End ℂ V} {H : Fin d → Module.End ℂ W}
    (T : V → W) (h : ∀ i x, T (F i x) = H i (T x)) (x : V) :
    T ((List.ofFn F).prod x) = (List.ofFn H).prod (T x) := by
  simp only [List.ofFn_eq_map]
  generalize List.finRange d = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,Module.End.mul_apply,h,ih]

end Upq.Angular.Order
