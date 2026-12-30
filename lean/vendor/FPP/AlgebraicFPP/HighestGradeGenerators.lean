import AlgebraicFPP.HighestGradeTensor

/-! Maximal grading and generation by negative eigenspaces. -/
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
variable {l : Type} [LieRing l] [LieAlgebra ℂ l] (ρ : l →ₗ⁅ℂ⁆ Module.End ℂ V)
  (H : l) (s : ℂ) (v : V)

/-- If the Lie algebra is spanned by negative directions and
operators preserving the generating line, that line has the
unique maximal grade. -/
theorem of_generators (hv : ρ H v = s • v)
    (hgen : ∀ T : Submodule ℂ V, v ∈ T → (∀ x y, y ∈ T → ρ x y ∈ T) → ∀ y, y ∈ T)
    (hspan : ∀ N : Submodule ℂ l,
      (∀ x, (∃ a : ℂ, a.re < 0 ∧ ⁅H,x⁆ = a • x) ∨ (∃ c : ℂ, ρ x v = c • v) → x ∈ N) →
      ∀ x, x ∈ N) : HighestGrade (ρ H) s v := by
  let neg (x : l) := ∃ a : ℂ, a.re < 0 ∧ ⁅H,x⁆ = a • x
  let S : Submodule ℂ V := sInf {U : Submodule ℂ V |
    v ∈ U ∧ ∀ x, neg x → ∀ y ∈ U, ρ x y ∈ U}
  have hs : v ∈ S := Submodule.mem_sInf.mpr fun _ h ↦ h.1
  have hn (x) (hx : neg x) (u) (hu : u ∈ S) : ρ x u ∈ S :=
    Submodule.mem_sInf.mpr fun _ h ↦ h.2 x hx u (Submodule.mem_sInf.mp hu _ h)
  have hall : S ≤ S ⊓ ⨅ x : l, S.comap (ρ x) := by
    apply sInf_le
    constructor
    · refine ⟨hs,(Submodule.mem_iInf (fun x : l ↦ S.comap (ρ x))).mpr ?_⟩
      have h := hspan (S.comap (ρ.toLinearMap.flip v)) (by
        rintro x (hx|⟨c,hc⟩)
        · exact hn x hx v hs
        change ρ x v ∈ S
        rw [hc]
        exact S.smul_mem _ hs)
      exact fun x ↦ h x
    rintro x hx u ⟨hu,hu'⟩
    have he (y : l) : ρ y u ∈ S := (Submodule.mem_iInf (fun x : l ↦ S.comap (ρ x))).mp hu' y
    refine ⟨hn x hx u hu,(Submodule.mem_iInf (fun x : l ↦ S.comap (ρ x))).mpr (fun y ↦ ?_)⟩
    change ρ y (ρ x u) ∈ S
    have e := LinearMap.congr_fun (ρ.map_lie y x) u
    rw [Ring.lie_def,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply] at e
    rw [sub_eq_iff_eq_add.mp e.symm]
    exact S.add_mem (he _) (hn x hx _ (he y))
  have hg := hgen S hs (fun x u h ↦ (Submodule.mem_iInf (fun x : l ↦ S.comap (ρ x))).mp (hall h).2 x)
  let L := {u : V | ∃ z : ℂ, z.re < s.re ∧ ρ H u = z • u}
  let U := Submodule.span ℂ (insert v L)
  have hSU : S ≤ U := by
    apply sInf_le
    refine ⟨Submodule.subset_span (Set.mem_insert v L),?_⟩
    rintro x ⟨a,ha,hx⟩
    have hy (y : V) (z : ℂ) (hle : z.re ≤ s.re) (he : ρ H y = z • y) : ρ x y ∈ U := by
      refine Submodule.subset_span (Set.mem_insert_of_mem v
        (show ρ x y ∈ L from ⟨a+z,by rw [Complex.add_re]; linarith,?_⟩))
      have e := LinearMap.congr_fun (ρ.map_lie H x) y
      rw [hx,map_smul,LinearMap.smul_apply,Ring.lie_def,LinearMap.sub_apply,
        Module.End.mul_apply,Module.End.mul_apply,he,map_smul] at e
      rw [add_smul]
      exact sub_eq_iff_eq_add.mp e.symm
    suffices hu : U ≤ U.comap (ρ x) from fun _ h ↦ hu h
    apply Submodule.span_le.mpr
    rintro _ (rfl|⟨z,hz,e⟩)
    · exact hy _ s le_rfl hv
    exact hy _ z hz.le e
  refine ⟨hv,?_⟩
  intro W hw hl y
  have hu : U ≤ W := Submodule.span_le.mpr (by
    rintro _ (rfl|⟨z,hz,e⟩)
    · exact hw
    exact hl z hz _ e)
  exact hu (hSU (hg y))

end HighestGrade

end ClassicalFPP
