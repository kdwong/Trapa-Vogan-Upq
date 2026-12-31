import Upq.Aq.ExactPair

/-! # Additivity and uniqueness of composition classes -/

noncomputable section
open ClassicalFPP CategoryTheory
open scoped Classical
namespace Upq.Aq.Pf
open Representations
variable {p q : ℕ} {G : UnitaryPair p q}
  {W X Y Z U V : Representations.{0} G.pair} {A B C : Virtual G}

namespace ExactPair

theorem kernel (f : X ⟶ Z) (h : Function.Surjective (linearMap f)) :
    ExactPair (kernelInclusion f) f :=
  ⟨kernelInclusion_injective _,h,range_kernelInclusion _⟩

theorem cut {i : Y ⟶ X} {f : X ⟶ Z} (s : ExactPair i f) (h : Series G X A) :
    ∃ B C, Series G Y B ∧ Series G Z C ∧ A = B + C := by
  induction h generalizing Y Z with
  | nil hx => exact ⟨0,0,.nil s.inj.subsingleton,.nil s.onto.subsingleton,(zero_add _).symm⟩
  | @cons X U A T j g hj hg he _ ih =>
    have t : ExactPair j g := ⟨hj,hg,he⟩
    by_cases h : i ≫ g = 0
    · obtain ⟨q,hq⟩ := exists_factor_of_kernel_le f s.onto g (by
        rw [← s.exact,LinearMap.range_le_ker_iff,← linearMap_comp,h,linearMap_zero])
      have ho : Function.Surjective (linearMap q) := by
        intro u
        obtain ⟨x,hx⟩ := hg u
        exact ⟨linearMap f x,(DFunLike.congr_fun (congrArg linearMap hq) x).trans hx⟩
      have tq : ExactPair j (f ≫ q) := hq.symm ▸ t
      obtain ⟨a,b,r⟩ := s.pull tq (kernel q ho)
      obtain ⟨B,C,hB,hC,hA⟩ := ih r
      exact ⟨B,_,hB,.cons T _ q (kernelInclusion_injective q) ho (range_kernelInclusion q) hC,
        by rw [hA,add_assoc]⟩
    have ho := T.property.2.surjective _ h
    obtain ⟨a,r⟩ := s.restrict t (kernel _ ho)
    obtain ⟨B,C,hB,hC,hA⟩ := ih r
    exact ⟨_,C,.cons T _ _ (kernelInclusion_injective _) ho (range_kernelInclusion _) hB,hC,
      by rw [hA,add_right_comm]⟩

/-- Prescribing a series of the quotient identifies precisely the
composition class that must be subtracted from the middle term. -/
theorem extension {i : Y ⟶ X} {f : X ⟶ Z} (s : ExactPair i f) (h : Series G Z C) :
    Series G X A ↔ Series G Y (A - C) := by
  induction h generalizing X Y A with
  | nil hz =>
    have ho : Function.Surjective (linearMap i) := fun x ↦ s.lift (hz.elim _ 0)
    let e := isoOfBijective i ⟨s.inj,ho⟩
    rw [sub_zero]
    exact ⟨fun h ↦ h.of_iso e,fun h ↦ h.of_iso e.symm⟩
  | @cons Z V C T k g hk hg he _ ih =>
    have ho : Function.Surjective (linearMap (f ≫ g)) := hg.comp s.onto
    have t := kernel _ ho
    obtain ⟨a,b,r⟩ := s.pull t (show ExactPair k g from ⟨hk,hg,he⟩)
    rw [add_comm C,← sub_sub,← ih r]
    constructor
    · intro hX
      obtain ⟨B,D,hB,hD,rfl⟩ := t.cut hX
      rw [hD.simple T.property.1 T.property.2,add_sub_cancel_right]
      exact hB
    intro hK
    have hX := Series.cons T _ _ t.inj t.onto t.exact hK
    rwa [sub_add_cancel] at hX

theorem add {i : Y ⟶ X} {f : X ⟶ Z} (s : ExactPair i f)
    (hY : Series G Y B) (hZ : Series G Z C) : Series G X (B + C) := by
  rwa [s.extension hZ,add_sub_cancel_right]

end ExactPair

theorem Series.unique (h : Series G X A) (g : Series G X B) : A = B := by
  have s := ExactPair.kernel (𝟙 X) (fun x ↦ ⟨x,rfl⟩)
  have hz : Subsingleton (linearKernel (𝟙 X)).asGK.V := by
    refine ⟨fun x y ↦ s.inj ?_⟩
    exact (s.zero x).trans (s.zero y).symm
  exact sub_eq_zero.mp ((s.extension g).mp h |>.trivial hz)

end Upq.Aq.Pf
end
