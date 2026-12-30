import ClassicalFPP.SectionFourSymplecticCoroots
import Mathlib.LinearAlgebra.BilinearForm.Hom

noncomputable section
open Module
open scoped Classical

namespace ClassicalFPP.SectionFour

variable {I V N ι : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup N] [Module ℂ N] [Finite ι]
  (P : RootPairing ι ℂ V N) [P.IsRootSystem] (B : P.InvariantForm)
  (e : Basis I ℂ V) (he : Set.range P.root = symplecticCoordinateRoots e)

include he in
theorem complex_symplectic_invariantForm_diagonal_ne_zero (i : I) :
    B.form (e i) (e i) ≠ 0 := by
  obtain ⟨α, hα⟩ : ∃ α, P.root α = 2 • e i := by
    change 2 • e i ∈ Set.range P.root
    rw [he]
    exact ⟨Sum.inl i, Sum.inr i, by simp, by simp [signedCoordinateVector, two_smul]⟩
  intro hz
  apply B.ne_zero α
  rw [hα]
  simp [map_nsmul, LinearMap.smul_apply, hz]

/-- The invariant form normalized so that each coordinate vector has square one. -/
def normalizedSymplecticInvariantForm (i₀ : I) : P.InvariantForm where
  form := (B.form (e i₀) (e i₀))⁻¹ • B.form
  symm := ⟨fun x y ↦ congrArg (fun z : ℂ ↦ (B.form (e i₀) (e i₀))⁻¹ * z)
    (B.symm.eq x y)⟩
  ne_zero α := mul_ne_zero
    (inv_ne_zero (complex_symplectic_invariantForm_diagonal_ne_zero P B e he i₀)) (B.ne_zero α)
  isOrthogonal_reflection α x y :=
    congrArg (fun z : ℂ ↦ (B.form (e i₀) (e i₀))⁻¹ * z) (B.isOrthogonal_reflection α x y)

theorem normalizedSymplecticInvariantForm_apply (i₀ : I) (x y : V) :
    (normalizedSymplecticInvariantForm P B e he i₀).form x y =
      ∑ i, e.repr x i * e.repr y i := by
  let A := normalizedSymplecticInvariantForm P B e he i₀
  have hgram (i j : I) : A.form (e i) (e j) = if i = j then 1 else 0 := by
    change (B.form (e i₀) (e i₀))⁻¹ * B.form (e i) (e j) = _
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, complex_symplectic_invariantForm_diagonal_eq P B e he i i₀]
      exact inv_mul_cancel₀ (complex_symplectic_invariantForm_diagonal_ne_zero P B e he i₀)
    · rw [if_neg hij, complex_symplectic_invariantForm_off_diagonal P B e he i j hij,
        mul_zero]
  let F : LinearMap.BilinForm ℂ V :=
    ∑ i, LinearMap.BilinForm.linMulLin (e.coord i) (e.coord i)
  have hform : A.form = F := by
    apply LinearMap.BilinForm.ext_basis e
    intro i j
    rw [hgram]
    simp [F, Basis.coord_apply, Finsupp.single_apply, eq_comm]
  exact (congrArg (fun G : LinearMap.BilinForm ℂ V ↦ G x y) hform).trans
    (by simp [F, Basis.coord_apply])

end ClassicalFPP.SectionFour
