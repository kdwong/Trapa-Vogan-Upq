import AlgebraicFPP.HighestGradeTensor

/-! The centralizer action on the maximal grade. -/
noncomputable section
open Langlands.RealCoveringGroups TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E V : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]

namespace HighestGrade
variable {T : Module.End ℂ V} {s : ℂ} {v : V}

/-- Every vector of the initial weight lies on the prescribed line. -/
theorem proportional (hv : HighestGrade T s v) {x : V} (hx : T x = s • x) :
    ∃ c : ℂ, c • v = x := by
  let L := T.eigenspace s
  let M := ⨆ z ∈ {a : ℂ | a ≠ s}, T.eigenspace z
  have hd : Disjoint L M :=
    T.eigenspaces_iSupIndep.disjoint_biSup (show s ∉ {a : ℂ | a ≠ s} by simp)
  have h : x ∈ (Submodule.span ℂ {v}) ⊔ M := by
    apply hv.2
    · exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton v))
    intro z hz y hy
    have hn : z ≠ s := fun h ↦ hz.ne (congrArg Complex.re h)
    exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem z
      (Submodule.mem_iSup_of_mem hn (Module.End.mem_eigenspace_iff.mpr hy)))
  obtain ⟨u,hu,w,hw,e⟩ := Submodule.mem_sup.mp h
  have hl : Submodule.span ℂ {v} ≤ L := Submodule.span_le.mpr
    (Set.singleton_subset_iff.mpr (Module.End.mem_eigenspace_iff.mpr hv.1))
  have hw' : w ∈ L := by
    have he := L.sub_mem (show x ∈ L from Module.End.mem_eigenspace_iff.mpr hx) (hl hu)
    rwa [← e,add_sub_cancel_left] at he
  rw [← e,(Submodule.disjoint_def.mp hd) w hw' hw,add_zero]
  exact Submodule.mem_span_singleton.mp hu

/-- The centralizer of the grading acts by scalars on the maximal
line. This is valid also when its ambient space is infinite dimensional. -/
theorem scalar_of_central {l : Type} [LieRing l] [LieAlgebra ℂ l]
    (ρ : l →ₗ⁅ℂ⁆ Module.End ℂ V) {H : l} (hv : HighestGrade (ρ H) s v)
    (D : l) (hc : ⁅H,D⁆ = 0) : ∃ c : ℂ, ρ D v = c • v := by
  suffices h : ρ H (ρ D v) = s • ρ D v by
    obtain ⟨a,e⟩ := hv.proportional h
    exact ⟨a,e.symm⟩
  have h := LinearMap.congr_fun (ρ.map_lie H D) v
  rw [hc,map_zero,Ring.lie_def,LinearMap.sub_apply,Module.End.mul_apply,
    Module.End.mul_apply,hv.1,map_smul,LinearMap.zero_apply] at h
  exact sub_eq_zero.mp h.symm

end HighestGrade

end ClassicalFPP
