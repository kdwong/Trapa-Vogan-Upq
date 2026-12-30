import ClassicalFPP.SphericalMomentsValue

/-! # Specialization at zero from all sufficiently large integers -/

noncomputable section
open Filter ClassicalFPP.SphericalMoments
namespace Upq.Specialization

/-- The value at zero of a rational function prescribed only on a tail.
After translating the tail by n, its value at zero is the value at −n
of the translated function. -/
def Scalar (f : ℕ → ℂ) (z : ℂ) : Prop :=
  ∀ᶠ n : ℕ in atTop, HasValue (-(n : ℂ)) (fun m ↦ f (n+m)) z

namespace Scalar
variable {f g : ℕ → ℂ} {z w : ℂ}

theorem unique (hf : Scalar f z) (hg : Scalar f w) : z = w :=
  let ⟨_,h,k⟩ := (hf.and hg).exists
  h.unique k

theorem const (z : ℂ) : Scalar (fun _ ↦ z) z :=
  Eventually.of_forall fun _ ↦ HasValue.const _ z

theorem param : Scalar (fun n ↦ (n:ℂ)) 0 := by
  refine Eventually.of_forall fun n ↦ ?_
  simpa only [Nat.cast_add,add_neg_cancel] using
    (HasValue.const (-(n:ℂ)) n).add (HasValue.parameter _)

theorem add (hf : Scalar f z) (hg : Scalar g w) :
    Scalar (fun n ↦ f n + g n) (z+w) :=
  (hf.and hg).mono fun _ h ↦ h.1.add h.2

theorem mul (hf : Scalar f z) (hg : Scalar g w) :
    Scalar (fun n ↦ f n * g n) (z*w) :=
  (hf.and hg).mono fun _ h ↦ h.1.mul h.2

theorem sub (hf : Scalar f z) (hg : Scalar g w) :
    Scalar (fun n ↦ f n - g n) (z-w) :=
  (hf.and hg).mono fun _ h ↦ h.1.sub h.2

theorem eventually_ne (hf : Scalar f z) (hz : z ≠ 0) : ∀ᶠ i in atTop, f i ≠ 0 := by
  obtain ⟨N,P,Q,hq,h,he⟩ := hf.exists
  have hp : P ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hz hq (he.trans Polynomial.eval_zero)
  obtain ⟨K,hK⟩ := (P.finite_setOfPred_isRoot hp).preimage
    (Nat.cast_injective (R := ℂ)).injOn |>.bddAbove
  filter_upwards [eventually_gt_atTop (N+K)] with i hi
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right N K).trans hi.le)
  intro e
  exact (Nat.lt_of_add_lt_add_left hi).not_ge
    (hK (show P.eval (m:ℂ) = 0 by simp only [← h,e,zero_mul]))

theorem inv (hf : Scalar f z) (h : z ≠ 0) : Scalar (fun n ↦ (f n)⁻¹) z⁻¹ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf.eventually_ne h)
  filter_upwards [hf,eventually_ge_atTop N] with n hn hnn
  obtain ⟨P,Q,hq,hp,he⟩ := hn
  refine ⟨Q,P,he ▸ mul_ne_zero h hq,fun m ↦ ?_,by rw [← he,inv_mul_cancel_left₀ h]⟩
  rw [← hp,inv_mul_cancel_left₀ (hN _ (hnn.trans (Nat.le_add_right n m)))]

end Scalar
end Upq.Specialization
