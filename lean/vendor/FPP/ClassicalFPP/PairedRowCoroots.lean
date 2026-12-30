import ClassicalFPP.PairedRowReflections
import Mathlib.LinearAlgebra.RootSystem.RootPositive

/-! Coroots of sums and differences of two coordinate weights. -/

noncomputable section
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

variable {ι I V N : Type*} [Finite ι] [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup N] [Module ℂ N]

theorem complex_corootFunctional_eq_of_preserving_reflection (P : RootPairing ι ℂ V N)
    [P.IsRootSystem] (α : ι) (f : Module.Dual ℂ V) (hf : f (P.root α) = 2)
    (hpres : Set.MapsTo (Module.preReflection (P.root α) f) (Set.range P.root) (Set.range P.root)) :
    P.coroot' α = f := by
  apply Module.Dual.eq_of_preReflection_mapsTo (Set.finite_range P.root)
    RootPairing.IsRootSystem.span_root_eq_top
  · exact P.coroot_root_two α
  · exact P.mapsTo_reflection_root α
  · exact hf
  · exact hpres

theorem complex_orthogonal_difference_corootFunctional (P : RootPairing ι ℂ V N) [P.IsRootSystem]
    (E : Type*) (e : Basis I ℂ V) (he : Set.range P.root = compactRowCoordinateRoots E e)
    (α : ι) (i j : I) (hij : i ≠ j) (hα : P.root α = e i - e j) :
    P.coroot' α = e.coord i - e.coord j := by
  apply complex_corootFunctional_eq_of_preserving_reflection P α
  · norm_num [hα, Basis.coord_apply, Finsupp.single_apply, hij, hij.symm]
  · rw [hα, he]
    exact complex_coordinate_difference_reflection_preserves E e i j hij

theorem complex_orthogonal_sum_corootFunctional (P : RootPairing ι ℂ V N) [P.IsRootSystem]
    (E : Type*) (e : Basis I ℂ V) (he : Set.range P.root = compactRowCoordinateRoots E e)
    (α : ι) (i j : I) (hij : i ≠ j) (hα : P.root α = e i + e j) :
    P.coroot' α = e.coord i + e.coord j := by
  apply complex_corootFunctional_eq_of_preserving_reflection P α
  · norm_num [hα, Basis.coord_apply, Finsupp.single_apply, hij, hij.symm]
  · rw [hα, he]
    exact complex_coordinate_sum_reflection_preserves E e i j hij

theorem complex_invariantForm_two_mul_apply_root (P : RootPairing ι ℂ V N)
    (B : P.InvariantForm) (α : ι) (x : V) :
    2 * B.form x (P.root α) = P.coroot' α x * B.form (P.root α) (P.root α) := by
  have he := B.isOrthogonal_reflection α x (P.root α)
  rw [P.reflection_apply, P.reflection_apply_self] at he
  simp only [map_neg, map_sub, map_smul, LinearMap.neg_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at he
  linear_combination -he

end ClassicalFPP.SectionSix
