import AlgebraicFPP.CompactMatrixLines
import AlgebraicFPP.HighestGradeGenerators
import AlgebraicFPP.UnitaryRectangularSpace

/-! The maximal grading for a compact highest weight. -/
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

variable {k I V : Type} [LieRing k] [LieAlgebra ℂ k] [Fintype I] [LinearOrder I]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (j : k →ₗ⁅ℂ⁆ Matrix I I ℂ) (hi : Function.Injective j)
  (ρ : k →ₗ⁅ℂ⁆ Module.End ℂ V)
  (σ : I → Bool) (r : I → ℝ) (w : I → ℂ)

/-- The matrix unit in row $a$ and column $b$ has grade equal
to the difference of the two diagonal entries. -/
theorem diagonal_single_bracket (a b : I) :
    ⁅diagonal (fun i ↦ (r i : ℂ)),single a b (1 : ℂ)⁆ =
      ((r a : ℂ) - (r b : ℂ)) • single a b (1 : ℂ) := by
  rw [Ring.lie_def]
  ext i l
  rw [Matrix.sub_apply,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul]
  by_cases h : a = i ∧ b = l
  · obtain ⟨rfl,rfl⟩ := h
    simp
  simp [Matrix.single_apply,h]

include hi in
/-- A highest weight constant on each equal-grade interval has a
one-dimensional maximal eigenspace for the corresponding grading. -/
theorem matrix_highest_grade (hc : ∀ X, j X ∈ compact σ)
    (hu : ∀ a b, σ a = σ b → ∃ X, j X = single a b 1)
    (hr : ∀ a b, σ a = σ b → a < b → r b ≤ r a)
    (hw : ∀ a b, σ a = σ b → r a = r b → w a = w b)
    (H : k) (hH : j H = diagonal (fun i ↦ (r i : ℂ))) (v : V) (hv : v ≠ 0)
    (hd : ∀ X (d : I → ℂ), j X = diagonal d → ρ X v = (∑ i, w i * d i) • v)
    (he : ∀ X a b, a < b → j X = single a b 1 → ρ X v = 0)
    (hgen : ∀ T : Submodule ℂ V, v ∈ T → (∀ x y, y ∈ T → ρ x y ∈ T) → ∀ y, y ∈ T) :
    HighestGrade (ρ H) (∑ i, w i * (r i : ℂ)) v := by
  apply HighestGrade.of_generators ρ H _ v (hd H _ hH) hgen
  intro N hn X
  apply mem_of_matrix_units j hi N X
  intro a b hab
  have hs : σ a = σ b := Classical.byContradiction fun h ↦ hab (hc X a b h)
  obtain ⟨Y,hy⟩ := hu a b hs
  refine ⟨Y,hn Y ?_,hy⟩
  rcases lt_trichotomy a b with h|h|h
  · exact .inr ⟨0,by rw [he Y a b h hy,zero_smul]⟩
  · subst b
    exact .inr ⟨_,hd Y (Pi.single a 1) (by rw [diagonal_single,hy])⟩
  rcases (hr b a hs.symm h).lt_or_eq with hlt|heq
  · refine .inl ⟨(r a : ℂ) - (r b : ℂ),by simpa [sub_neg] using hlt,?_⟩
    apply hi
    rw [LieHom.map_lie,hH,hy,map_smul,hy,diagonal_single_bracket]
  obtain ⟨Z,hz⟩ := hu b a hs.symm
  refine .inr ⟨0,?_⟩
  rw [zero_smul]
  apply opposite_unit_kills j hi ρ h.ne hz hy hv (he Z b a h hz)
  intro T hT
  rw [← diagonal_single,← diagonal_single,diagonal_sub] at hT
  rw [hd T _ hT]
  simp only [mul_sub,Finset.sum_sub_distrib]
  simp [Pi.single_apply,hw a b hs heq]

end UnitarySection

end ClassicalFPP
