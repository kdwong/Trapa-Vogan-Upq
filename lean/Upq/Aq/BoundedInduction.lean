import Upq.Aq.SpectralLength
import Upq.Aq.EulerSum
import Upq.Aq.Minimum
import Upq.Aq.CompactMultiplicity
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! # Finite length and the cohomological bound for parabolic induction -/

noncomputable section
open ClassicalFPP CategoryTheory RationalComodule TauCeti.Comodule
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.WeylTensor
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} (P : Parabolic G I)
  (Z : Representations.{0} P.pair)

theorem coinduction_admissible (hz : FiniteDimensional ℂ Z.V) (s : ℂ)
    (hs : ∀ z, P.normalized Z P.grading z = s • z) :
    FiniteTypeMultiplicities (P.N.normalizedCoinductionFunctor.obj Z).coaction := by
  obtain ⟨t,ht⟩ := P.grading_tangent
  intro m τ _
  let := τ
  refine RationalCoinduction.finite_compactHom_of_graded_coinduction P.N.parabolic
    (P.N.normalizedInflationFunctor.obj Z) P.N.ambient_bracket P.N.ambientPresentation.separates
    P.isCompl.symm P.oppositeBasis P.rootGrade (P.into P.grading) P.oppositeWeight
    P.rootGrade_neg t ht s hs ?_ (Fin m → ℂ)
  intro T _ _ _ c
  let := c
  let Y := P.N.normalizedInflationFunctor.obj Z
  let := Y.coaction
  have : FiniteDimensional ℂ Y.V := hz
  let F : Hom ℂ P.B T Y.V →ₗ[ℂ] T →ₗ[ℂ] Y.V :=
    { toFun := Hom.toLinearMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_injective F fun f g h ↦ Hom.ext fun t ↦ LinearMap.congr_fun h t

theorem induction_bound {X : Representations.{0} G.pair} {μ : Dominant p q}
    {j : ℕ} (e : X ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj Z)
    (ho : G.Occurs X μ) :
    j ≤ Module.finrank ℂ (Rows.compactLie G ⧸ P.compactLevi.toSubmodule) := by
  let := Parabolic.compact_finite G
  obtain ⟨W,_,f,hf,_⟩ := P.cochain e ho
  by_contra! h
  have h0 : Subsingleton (↥(⋀[ℂ]^j (Rows.compactLie G ⧸ P.compactLevi.toSubmodule))) := by
    rw [← not_nontrivial_iff_subsingleton,← Module.finrank_pos_iff (R := ℂ),
      exteriorPower.finrank_eq,Nat.choose_eq_zero_of_lt h]
    exact lt_irrefl _
  apply hf
  apply TensorProduct.ext'
  intro x y
  rw [h0.elim x 0,TensorProduct.zero_tmul,map_zero,map_zero]

theorem has_euler_of_spectrum (hz : FiniteDimensional ℂ Z.V) (s : ℂ)
    (hs : ∀ z, P.normalized Z P.grading z = s • z) (L : Multiset ℤ)
    (hL : ∀ j, Spectrum G ((P.N.rightInductionFunctor G.algebraic.preservesBracket j).obj Z) L) :
    ∃ A, HasEuler P Z A := by
  have ha := coinduction_admissible P Z hz s hs
  have hl (j : ℕ) := spectral_length (P.admissible (Iso.refl _) ha) (hL j)
  choose B hB using fun j ↦ (hl j).1
  let n := Module.finrank ℂ (Rows.compactLie G ⧸ P.compactLevi.toSubmodule)
  refine ⟨_,max P.N.degree n,le_max_left _ _,B,hB,?_,rfl⟩
  intro j hj
  rw [← not_nontrivial_iff_subsingleton]
  intro hn
  obtain ⟨μ,hμ⟩ := (hl j).2 hn
  exact (not_le.mpr hj) ((induction_bound P Z (Iso.refl _) hμ).trans (le_max_right _ n))

end Upq.Aq.Pf.WeylTensor
end
