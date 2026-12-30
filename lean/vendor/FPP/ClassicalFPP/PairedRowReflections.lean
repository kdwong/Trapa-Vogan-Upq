import ClassicalFPP.SignedRowRoots
import Mathlib.LinearAlgebra.Reflection

/-! Changes of sign and reflections in sums and differences of coordinate weights. -/

noncomputable section
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

theorem compactRowCoordinateRoots_mapsTo {E I V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : V →ₗ[ℂ] W) (hA : Function.Injective A) (v : I → V) :
    Set.MapsTo A (compactRowCoordinateRoots E v) (compactRowCoordinateRoots E (A ∘ v)) := by
  rintro ν ⟨hn, hs⟩
  refine ⟨fun hz ↦ hn (hA (hz.trans (map_zero A).symm)), ?_⟩
  rcases hs with ⟨hE, i, rfl | rfl⟩ | ⟨i, j, hij, rfl | rfl | rfl⟩
  · exact Or.inl ⟨hE, i, Or.inl rfl⟩
  · exact Or.inl ⟨hE, i, Or.inr (map_neg A (v i))⟩
  · exact Or.inr ⟨i, j, hij, Or.inl (map_sub A (v i) (v j))⟩
  · exact Or.inr ⟨i, j, hij, Or.inr (Or.inl (map_add A (v i) (v j)))⟩
  · refine Or.inr ⟨i, j, hij, Or.inr (Or.inr ?_)⟩
    rw [map_neg, map_add]
    rfl

section Reflections
variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
  (E : Type*) (e : Basis I ℂ V)

theorem complex_signed_permutation_preserves_roots (A : V →ₗ[ℂ] V) (hA : Function.Injective A)
    (σ : I ≃ I) (s : I → Bool)
    (h : ∀ i, A (e i) = if s i then -e (σ i) else e (σ i)) :
    Set.MapsTo A (compactRowCoordinateRoots E e) (compactRowCoordinateRoots E e) := by
  have hr : compactRowCoordinateRoots E (A ∘ e) = compactRowCoordinateRoots E e := by
    rw [show A ∘ e = (fun i ↦ if s i then -e (σ i) else e (σ i)) from funext h]
    rw [compactRowCoordinateRoots_signed]
    exact compactRowCoordinateRoots_reindex σ e
  have hm := compactRowCoordinateRoots_mapsTo (E := E) A hA e
  rw [hr] at hm
  exact hm

theorem complex_coordinate_difference_reflection_basis (i j : I) (hij : i ≠ j) (k : I) :
    Module.preReflection (e i - e j) (e.coord i - e.coord j) (e k) = e (Equiv.swap i j k) := by
  by_cases hi : k = i
  · subst k
    simp [Module.preReflection_apply, Basis.coord_apply, Finsupp.single_apply, hij, hij.symm]
  · by_cases hj : k = j
    · subst k
      simp [Module.preReflection_apply, Basis.coord_apply, Finsupp.single_apply, hij, hij.symm]
    · simp [Module.preReflection_apply, Basis.coord_apply, Finsupp.single_apply,
        hi, Ne.symm hi, hj, Ne.symm hj, Equiv.swap_apply_of_ne_of_ne hi hj]

theorem complex_coordinate_sum_reflection_basis (i j : I) (hij : i ≠ j) (k : I) :
    Module.preReflection (e i + e j) (e.coord i + e.coord j) (e k) =
      if k = i ∨ k = j then -e (Equiv.swap i j k) else e (Equiv.swap i j k) := by
  by_cases hi : k = i
  · subst k
    simp [Module.preReflection_apply, Basis.coord_apply, Finsupp.single_apply, hij, hij.symm]
  · by_cases hj : k = j
    · subst k
      simp [Module.preReflection_apply, Basis.coord_apply, Finsupp.single_apply, hij, hij.symm]
    · simp [Module.preReflection_apply, Basis.coord_apply, Finsupp.single_apply,
        hi, Ne.symm hi, hj, Ne.symm hj, Equiv.swap_apply_of_ne_of_ne hi hj]

theorem complex_coordinate_difference_reflection_preserves (i j : I) (hij : i ≠ j) :
    Set.MapsTo (Module.preReflection (e i - e j) (e.coord i - e.coord j))
      (compactRowCoordinateRoots E e) (compactRowCoordinateRoots E e) := by
  have hn : (e.coord i - e.coord j) (e i - e j) = 2 := by
    norm_num [Basis.coord_apply, Finsupp.single_apply, hij, hij.symm]
  apply complex_signed_permutation_preserves_roots E e
    (Module.preReflection (e i - e j) (e.coord i - e.coord j))
    (Module.involutive_preReflection hn).injective
    (Equiv.swap i j) (fun _ ↦ false)
  intro k
  simpa only [Bool.false_eq_true, if_false] using complex_coordinate_difference_reflection_basis e i j hij k

theorem complex_coordinate_sum_reflection_preserves (i j : I) (hij : i ≠ j) :
    Set.MapsTo (Module.preReflection (e i + e j) (e.coord i + e.coord j))
      (compactRowCoordinateRoots E e) (compactRowCoordinateRoots E e) := by
  have hn : (e.coord i + e.coord j) (e i + e j) = 2 := by
    norm_num [Basis.coord_apply, Finsupp.single_apply, hij, hij.symm]
  apply complex_signed_permutation_preserves_roots E e
    (Module.preReflection (e i + e j) (e.coord i + e.coord j))
    (Module.involutive_preReflection hn).injective
    (Equiv.swap i j) (fun k ↦ decide (k = i ∨ k = j))
  intro k
  rw [complex_coordinate_sum_reflection_basis e i j hij]
  by_cases hk : k = i ∨ k = j <;> simp [hk]

theorem complex_coordinate_short_reflection_basis (i k : I) :
    Module.preReflection (e i) (2 • e.coord i) (e k) = if k = i then -e k else e k := by
  by_cases h : k = i
  · subst k
    simp [Module.preReflection_apply, Basis.coord_apply, Finsupp.single_apply, two_smul]
    module
  · simp [Module.preReflection_apply, Basis.coord_apply, Finsupp.single_apply, h, Ne.symm h]

theorem complex_coordinate_short_reflection_preserves (i : I) :
    Set.MapsTo (Module.preReflection (e i) (2 • e.coord i))
      (compactRowCoordinateRoots E e) (compactRowCoordinateRoots E e) := by
  have hn : (2 • e.coord i) (e i) = 2 := by simp [Basis.coord_apply, Finsupp.single_apply]
  apply complex_signed_permutation_preserves_roots E e
    (Module.preReflection (e i) (2 • e.coord i)) (Module.involutive_preReflection hn).injective
    (Equiv.refl I) (fun k ↦ decide (k = i))
  intro k
  rw [complex_coordinate_short_reflection_basis]
  by_cases hk : k = i <;> simp [hk]

end Reflections
end ClassicalFPP.SectionSix
