import Upq.ExchangeFrame

/-! # Change of the diagonal characters under an adjacent transposition -/

noncomputable section
open Finset Module
namespace Upq.Angular
namespace Transposition
variable {V : Type} [AddCommGroup V] [Module ℂ V]

variable {ι : Type} [DecidableEq ι]

namespace Frame
variable {S : Frame ι} {U : ι → ι → End ℂ V} {f : V →ₗ[ℂ] ℂ} {r : ℝ}

def root (a b i : ι) : ℂ := (if i = a then 1 else 0) - if i = b then 1 else 0

private theorem cartan (h : TensorPair.MatrixUnits U) (i a b : ι) (v : V) :
    U i i (U a b v) - U a b (U i i v) = root a b i • U a b v := by
  rw [h i i a b v,root]
  split_ifs with e₁ e₂ <;> subst_vars <;> simp

theorem Highest.diagonal (h : S.Highest U f r) {δ : ℂ} {i : ι}
    (hd : ∀ v, f (U i i v) = δ * f v) (v : V) :
    h.pair.series 0 (U i i v) =
      (δ - root S.a S.b i + root S.c S.d i) * h.pair.series 0 v := by
  have hf (x : V) : h.pair.F (U i i x) =
      U i i (h.pair.F x) + root S.a S.b i • h.pair.F x := by
    change U S.b S.a _ = U i i (U S.b S.a x) + _ • U S.b S.a x
    rw [sub_eq_iff_eq_add.mp (cartan h.bracket i S.b S.a x),
      show root S.b S.a i = -root S.a S.b i by unfold root; abel,neg_smul]
    abel
  have hk (x : V) : h.pair.K (U i i x) = U i i (h.pair.K x) -
      (root S.a S.b i - root S.c S.d i) • h.pair.E x - root S.c S.d i • h.pair.K x := by
    change S.up U (U i i x) = U i i (S.up U x) - _ • U S.a S.b x - _ • S.up U x
    simp only [up,LinearMap.add_apply,map_add,sub_eq_iff_eq_add.mp (cartan h.bracket i S.a S.b x),
      sub_eq_iff_eq_add.mp (cartan h.bracket i S.c S.d x),smul_add,sub_smul]
    abel
  simpa only [Nat.cast_zero,mul_zero,add_zero] using h.pair.diagonal hd hf hk 0 v

end Frame
end Transposition
end Upq.Angular
end
