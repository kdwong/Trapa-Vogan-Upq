import ClassicalFPP.SectionFourMatrixHighestModule

/-! Two elementary facts about compact matrix units. -/
noncomputable section
open LieAlgebra LieModule Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {k I V : Type} [LieRing k] [LieAlgebra ℂ k] [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (j : k →ₗ⁅ℂ⁆ Matrix I I ℂ) (hi : Function.Injective j)
  (ρ : k →ₗ⁅ℂ⁆ Module.End ℂ V)

include hi in
theorem mem_of_matrix_units (N : Submodule ℂ k) (X : k)
    (h : ∀ a b, j X a b ≠ 0 → ∃ Y ∈ N, j Y = single a b 1) : X ∈ N := by
  let S := N.map j.toLinearMap
  have he : j X ∈ S := by
    rw [matrix_eq_sum_single (j X)]
    refine S.sum_mem fun a _ ↦ S.sum_mem fun b _ ↦ ?_
    by_cases hz : j X a b = 0
    · rw [hz,single_zero]
      exact S.zero_mem
    obtain ⟨Y,hY,hj⟩ := h a b hz
    have hy : single a b (1:ℂ) ∈ S := ⟨Y,hY,hj⟩
    simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using S.smul_mem (j X a b) hy
  obtain ⟨Y,hY,he'⟩ := he
  exact (hi he') ▸ hY

include hi in
/-- If the raising operator kills a vector and the coroot weight
is zero, the lowering operator also kills that vector. -/
theorem opposite_unit_kills {a b : I} (hne : a ≠ b)
    {X Y : k} (hx : j X = single a b 1) (hy : j Y = single b a 1)
    {v : V} (hv : v ≠ 0) (he : ρ X v = 0)
    (hz : ∀ H, j H = single a a 1 - single b b 1 → ρ H v = 0) :
    ρ Y v = 0 := by
  have t := TauCeti.isSl2Triple_matrix_single (S := ℂ) a b hne
  have h : j ⁅X,Y⁆ = single a a 1 - single b b 1 := by
    rw [LieHom.map_lie,hx,hy,t.lie_e_f]
  have ht : IsSl2Triple ⁅X,Y⁆ X Y := by
    refine ⟨fun e ↦ t.h_ne_zero (h.symm.trans (by rw [e,map_zero])),rfl,?_,?_⟩
    · apply hi
      rw [LieHom.map_lie,h,hx,map_nsmul,hx,t.lie_h_e_nsmul]
    apply hi
    rw [LieHom.map_lie,h,hy,map_neg,map_nsmul,hy,t.lie_h_f_nsmul]
  letI : LieRingModule k V := LieRingModule.compLieHom V ρ
  letI : LieModule ℂ k V := LieModule.compLieHom V ρ
  have hp : ht.HasPrimitiveVectorWith v (0:ℂ) :=
    ⟨hv,by rw [zero_smul]; exact hz _ h,he⟩
  have hf := hp.pow_toEnd_f_eq_zero_of_eq_nat (n := 0) (by simp)
  rw [Nat.zero_add,pow_one] at hf
  exact hf

end UnitarySection

end ClassicalFPP
