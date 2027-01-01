import Upq.Aq.HighestRelation

/-! # Common highest weights and nonzero intertwiners -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped Classical
namespace Upq.Aq.Highest
attribute [local instance 100] LieRing.ofAssociativeRing
variable {L U V : Type} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]

abbrev Positive := {z : ℂ // 0 < z.re}

def negative (H : L) : LieSubalgebra ℂ L where
  toSubmodule := ⨆ z : Positive, (LieModule.toEnd ℂ L L H).eigenspace (-z.val)
  lie_mem' := by
    intro x y hx hy
    let N := ⨆ z : Positive, (LieModule.toEnd ℂ L L H).eigenspace (-z.val)
    change ⁅x,y⁆ ∈ N
    induction hx using Submodule.iSup_induction' with
    | zero => rw [zero_lie]; exact N.zero_mem
    | add _ _ _ _ h k => rw [add_lie]; exact N.add_mem h k
    | mem a x hx =>
      induction hy using Submodule.iSup_induction' with
      | zero => rw [lie_zero]; exact N.zero_mem
      | add _ _ _ _ h k => rw [lie_add]; exact N.add_mem h k
      | mem b y hy =>
        have h : ⁅H,x⁆ = -a.val • x := Module.End.mem_eigenspace_iff.mp hx
        have k : ⁅H,y⁆ = -b.val • y := Module.End.mem_eigenspace_iff.mp hy
        let c : Positive := ⟨a.val+b.val,add_pos a.property b.property⟩
        apply Submodule.mem_iSup_of_mem c
        apply Module.End.mem_eigenspace_iff.mpr
        change ⁅H,⁅x,y⁆⁆ = -(a.val+b.val) • ⁅x,y⁆
        rw [leibniz_lie,h,k,smul_lie,lie_smul,neg_add,add_smul]

section
variable [LieRingModule L U] [LieModule ℂ L U]

def preserving (L : Type) [LieRing L] [LieAlgebra ℂ L] [LieRingModule L U] [LieModule ℂ L U]
    (u : U) : LieSubalgebra ℂ L where
  carrier := {x | ∃ a : ℂ, ⁅x,u⁆ = a • u}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,by rw [add_lie,ha,hb,add_smul]⟩
  smul_mem' := by
    rintro a x ⟨b,hb⟩
    exact ⟨a*b,by rw [smul_lie,hb,smul_smul]⟩
  lie_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨0,by rw [lie_lie,hb,ha,lie_smul,lie_smul,ha,hb,smul_comm,sub_self,zero_smul]⟩

end

/-- The lowering operators and the common eigenoperators span the
Lie algebra. The highest vectors need not generate the full modules. -/
theorem intertwiner {A : L →ₗ⁅ℂ⁆ Module.End ℂ U} {B : L →ₗ⁅ℂ⁆ Module.End ℂ V}
    (ha : Splits A) (hb : Splits B) (H : L) {u : U} {v : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : ∃ z : ℂ, A H u = z • u ∧ B H v = z • v)
    (hs : ∀ S : Submodule ℂ L,
      (∀ X, (∃ z : ℂ, A X u = z • u ∧ B X v = z • v) → X ∈ S) →
      (∀ X (a : ℂ), 0 < a.re → ⁅H,X⁆ = -a • X → X ∈ S) → S = ⊤) :
    ∃ f : U →ₗ[ℂ] V, f u ≠ 0 ∧ ∀ X x, f (A X x) = B X (f x) := by
  let : LieRingModule L U := LieRingModule.compLieHom U A
  let : LieModule ℂ L U := LieModule.compLieHom U A
  let : LieRingModule L V := LieRingModule.compLieHom V B
  let : LieModule ℂ L V := LieModule.compLieHom V B
  let : LieRingModule L (U × V) :=
    { bracket X x := (⁅X,x.1⁆,⁅X,x.2⁆)
      add_lie X Y x := Prod.ext (add_lie X Y x.1) (add_lie X Y x.2)
      lie_add X x y := Prod.ext (lie_add X x.1 y.1) (lie_add X x.2 y.2)
      leibniz_lie X Y x := Prod.ext (leibniz_lie X Y x.1) (leibniz_lie X Y x.2) }
  let : LieModule ℂ L (U × V) :=
    { smul_lie c X x := Prod.ext (smul_lie c X x.1) (smul_lie c X x.2)
      lie_smul c X x := Prod.ext (lie_smul c X x.1) (lie_smul c X x.2) }
  let C := LieSubmodule.lieSpan ℂ L ({(u,v)} : Set (U × V))
  let n := negative H
  let b := preserving L (u,v)
  have hspan : n.toSubmodule ⊔ b.toSubmodule = ⊤ := by
    refine hs _ (fun X h ↦ Submodule.mem_sup_right ?_)
      (fun X a hp hx ↦ Submodule.mem_sup_left ?_)
    · obtain ⟨c,h₁,h₂⟩ := h
      exact ⟨c,Prod.ext h₁ h₂⟩
    exact Submodule.mem_iSup_of_mem (⟨a,hp⟩ : Positive) (Module.End.mem_eigenspace_iff.mpr hx)
  obtain ⟨z,hu',hv'⟩ := he
  have hl := eigenspace_inf_lieSpan_eq_span_singleton_of_negative_generation n b hspan H
    (fun a : Positive ↦ a.val) (fun a ↦ a.property) le_rfl z (u,v) (Prod.ext hu' hv') (fun _ h ↦ h)
  refine of_relation ha hb C.toSubmodule (fun X x y h ↦ C.lie_mem (x := X) h)
    (LieSubmodule.subset_lieSpan rfl) ?_
  intro hm
  have ht : ((0:U),v) ∈ ℂ ∙ (u,v) := by
    rw [← hl]
    exact ⟨Module.End.mem_eigenspace_iff.mpr (Prod.ext (by
      change A H 0 = z • (0:U); simp) hv'),hm⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ht
  have hc' := (smul_eq_zero.mp (congrArg Prod.fst hc : c • u = 0)).resolve_right hu
  exact hv (by simpa [hc'] using (congrArg Prod.snd hc : c • v = v).symm)

end Upq.Aq.Highest
end
