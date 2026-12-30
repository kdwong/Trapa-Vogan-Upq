import Upq.OrderProjection

/-! # Triangularity for the two intervals in a common radial order -/

noncomputable section
open LinearMap
open scoped TensorProduct
namespace Upq.Angular
open Interlacing
variable {n a b : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem Order.BlockUpper.minus_one {A : Order a} {π : Fin a → Module.End ℂ V}
    {F G : Module.End ℂ V} {d : Fin a → ℝ} (h : A.BlockUpper π (F+G+1) d)
    (hp : Resolution π) {i j} (hij : A.earlier i j) (x : V) :
    π j ((F+G) (π i x)) = 0 := by
  have e := h.zero hij x
  have hn : j ≠ i := fun he ↦ A.not_earlier_self _ (he ▸ hij)
  rwa [LinearMap.add_apply,Module.End.one_apply,map_add,hp.disjoint hn,add_zero] at e

namespace Sides
variable {S : Sides n a b} {A : Order n} {π : Fin a → Module.End ℂ V} {ρ : Fin b → Module.End ℂ W}
    {s : Side V} {t : Side W} {u v : Fin a → ℝ} {w z : Fin b → ℝ}
    (hl : (S.L A).RadialBlocks π s.hi s.lo (s.cas+1) u v)
    (hr : (S.R A).RadialBlocks ρ t.hi t.lo (t.cas+1) w z)

theorem across (S : Sides n a b) (A : Order n) (i : Fin a) (k : Fin b) :
    ¬ A.earlier (S.left i) (S.right k) ↔ A.earlier (S.right k) (S.left i) := by
  unfold Order.earlier
  exact ⟨fun h ↦ lt_of_le_of_ne (le_of_not_gt h)
    (A.σ.symm.injective.ne (S.left_right i k).ne'),lt_asymm⟩

include hl hr

theorem order_triangular : (s.pair t (S.orderProj A π ρ)).Triangular := by
  have hp := hl.parts
  have hq := hr.parts
  refine ⟨by simp only [Side.pair,tensor_lr,tensor_rl],
    by simp only [Side.pair,tensor_lr,tensor_rl],by simp only [Side.pair,tensor_lr,tensor_rl],
    by simp only [Side.pair,tensor_lr,tensor_rl],?_,?_,?_,?_⟩
  · apply hp.tensor_zero hq
    intro i k x y
    simp only [Side.pair,Module.End.mul_apply,LinearMap.sub_apply,Module.End.one_apply,
      S.at_pair A hp hq]
    split
    · rw [sub_self,map_zero,map_zero]
    · next hn =>
      rw [sub_zero,onLeft_apply]
      apply (hp.tensorLeft W).ext
      intro j
      rw [S.left_entry A hp hq,map_zero]
      split
      · next he =>
        have hji : (S.L A).earlier j i := (S.L_earlier A _ _).mpr
          (lt_trans he ((S.across A i k).mp hn))
        rw [hl.lower.zero (((S.L A).reverse_earlier _ _).mpr hji),TensorProduct.zero_tmul]
      · rfl
  · apply hp.tensor_zero hq
    intro i k x y
    simp only [Side.pair,Module.End.mul_apply,← map_add (onLeft W),S.at_pair A hp hq]
    split
    · next he =>
      rw [onLeft_apply,LinearMap.sub_apply,Module.End.one_apply]
      apply (hp.tensorLeft W).ext
      intro j
      rw [map_sub,S.left_entry A hp hq,onLeft_apply,map_zero]
      split
      · exact sub_self _
      · next hn =>
        have hij : (S.L A).earlier i j := (S.L_earlier A _ _).mpr
          (lt_trans he ((S.across A j k).mp hn))
        rw [hl.upper.minus_one hp hij,TensorProduct.zero_tmul,sub_zero]
    · rw [map_zero,map_zero]
  · apply hp.tensor_zero hq
    intro i k x y
    simp only [Side.pair,Module.End.mul_apply,S.at_pair A hp hq]
    split
    · next he =>
      rw [onRight_apply,LinearMap.sub_apply,Module.End.one_apply]
      apply (hq.tensorRight V).ext
      intro j
      rw [map_sub,S.right_entry A hp hq,onRight_apply,map_zero]
      split
      · exact sub_self _
      · next hn =>
        have hjk : (S.R A).earlier j k := (S.R_earlier A _ _).mpr
          (lt_trans ((S.across A i j).mp hn) he)
        rw [hr.lower.zero (((S.R A).reverse_earlier _ _).mpr hjk),TensorProduct.tmul_zero,sub_zero]
    · rw [map_zero,map_zero]
  · apply hp.tensor_zero hq
    intro i k x y
    simp only [Side.pair,Module.End.mul_apply,← map_add (onRight V),LinearMap.sub_apply,
      Module.End.one_apply,S.at_pair A hp hq]
    split
    · rw [sub_self,map_zero,map_zero]
    · next hn =>
      rw [sub_zero,onRight_apply]
      apply (hq.tensorRight V).ext
      intro j
      rw [S.right_entry A hp hq,map_zero]
      split
      · next he =>
        have hkj : (S.R A).earlier k j := (S.R_earlier A _ _).mpr
          (lt_trans ((S.across A i k).mp hn) he)
        rw [hr.upper.minus_one hq hkj,TensorProduct.tmul_zero]
      · rfl

end Sides
end Upq.Angular
