import Upq.Aq.CompactCochain
import Upq.Aq.Coordinates
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! # A bound on the possible degrees of parabolic induction -/

noncomputable section
open ClassicalFPP CategoryTheory
open scoped Classical TensorProduct
namespace Upq.Aq.CompactRelative
variable {p q : ℕ} {G : UnitaryPair p q}
  {B : Type} [CommRing B] [HopfAlgebra ℂ B] (I : InductionStage G.pair B)
  {U : Representations.{0} I.parabolicPair} {X : Representations.{0} G.pair} {j : ℕ}

theorem degree_bound {V T X : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup X] [Module ℂ X]
    (f : (↥(⋀[ℂ]^j V) ⊗[ℂ] T) →ₗ[ℂ] X) (hf : f ≠ 0) : j ≤ Module.finrank ℂ V := by
  by_contra! h
  have h0 : Subsingleton (↥(⋀[ℂ]^j V)) := by
    rw [← not_nontrivial_iff_subsingleton,← Module.finrank_pos_iff (R := ℂ),
      exteriorPower.finrank_eq,Nat.choose_eq_zero_of_lt h]
    exact lt_irrefl _
  apply hf
  apply TensorProduct.ext'
  intro x y
  rw [h0.elim x 0,TensorProduct.zero_tmul,map_zero,map_zero]

theorem induction_bound {μ : Dominant p q} (e : X ≅ I.induced j U) (ho : G.Occurs X μ) :
    j ≤ Module.finrank ℂ (Rows.compactLie G ⧸ I.compactLeviImage.toSubmodule) := by
  let := Parabolic.compact_finite G
  obtain ⟨W,_,f,hf,_⟩ := cochain (G := G) I (U := U) e ho
  exact degree_bound f hf

theorem vanishing (e : X ≅ I.induced j U)
    (hj : Module.finrank ℂ (Rows.compactLie G ⧸ I.compactLeviImage.toSubmodule) < j) :
    Subsingleton X.V := by
  rw [← not_nontrivial_iff_subsingleton]
  intro hn
  obtain ⟨τ,hτ⟩ := exists_occurring_compactType X.coaction
  obtain ⟨μ,hμ⟩ := G.exists_label X τ
  apply hj.not_ge
  apply induction_bound I (U := U) e (μ := μ)
  rw [G.occurs_iff_space_ne_bot,hμ]
  exact Submodule.nontrivial_iff_ne_bot.mp (τ.isotypic_nontrivial_of_occurs _ hτ)

end Upq.Aq.CompactRelative
end
