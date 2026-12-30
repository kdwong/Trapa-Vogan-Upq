import Upq.CompactTensor
import Upq.Tangent
import ClassicalFPP.PairCategory
import ClassicalFPP.RationalCompactMultiplicityPositive
import ClassicalFPP.NormalizedCompactIntegral

/-! # Compact multiplicity spaces for an arbitrary Harish–Chandra module

The full theta module need not be irreducible. Its highest vectors
are used before any invariant form is known to be nondegenerate. -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule CategoryTheory
namespace Upq
open Upq.Compact
variable {p q : ℕ}

namespace UnitaryPair
open Langlands.RealCoveringGroups Representation
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The two families of compact matrix units are tangent to the compact group. -/
theorem compact_unit (G : UnitaryPair p q) (i j : Index p q) (h : sign i = sign j) :
    ∃ D, G.coords.lie (G.pair.inclusion D) = unitMatrix i j := by
  apply (G.coords.compactMatrixMap_range _).mpr
  apply UnitarySection.single_compact
  cases i <;> cases j <;> simp [sign,UnitarySection.row] at h ⊢ <;> norm_num at h

theorem units_tangent (G : UnitaryPair p q) (T : Representations.{0} G.pair)
    {i j : Index p q} {D} (h : G.coords.lie (G.pair.inclusion D) = unitMatrix i j) :
    G.units T i j = T.action (G.pair.inclusion D) :=
  congrArg T.action (G.coords.lie.symm_apply_eq.mpr h.symm)

/-- A compact intertwiner lifting the image of a morphism. -/
theorem compactLift (G : UnitaryPair p q) {X Y : Representations.{0} G.pair} (π : X ⟶ Y) :
    ∃ L : Y.V →ₗ[ℂ] X.V, Intertwines (G.units Y) (G.units X) L ∧
      ∀ y ∈ LinearMap.range (Representations.linearMap π), Representations.linearMap π (L y) = y := by
  have hA := G.algebraic.separates
  obtain ⟨e,hi,he⟩ := CompactHecke.normalizedLeftIntegral hA G.algebraic.linearReductivity
  obtain ⟨L,hL,hs⟩ := CompactHecke.exists_colinear_generalized_inverse X.coaction Y.coaction hA e hi he
    (Representations.linearMap π) (Representations.morphism_intertwines π).2.symm
  refine ⟨L,?_,by rintro _ ⟨x,rfl⟩; exact hs x⟩
  rintro ⟨⟨i,j⟩,hij⟩ v
  obtain ⟨D,hD⟩ := G.compact_unit i j hij
  let := X.coaction
  let := Y.coaction
  let F : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] G.A₀) Y.V X.V := ⟨L,hL⟩
  simp only [diagonalUnits,G.units_tangent Y hD,G.units_tangent X hD,Y.differential,X.differential]
  exact (differential_natural D F v).symm

theorem compactSection (G : UnitaryPair p q) {X Y : Representations.{0} G.pair}
    (π : X ⟶ Y) (ho : Function.Surjective (Representations.linearMap π)) :
    ∃ L : Y.V →ₗ[ℂ] X.V, Intertwines (G.units Y) (G.units X) L ∧
      ∀ y, Representations.linearMap π (L y) = y := by
  obtain ⟨L,hL,hs⟩ := G.compactLift π
  exact ⟨L,hL,fun y ↦ hs y (ho y)⟩

end UnitaryPair

namespace UnitaryPair
variable (G : UnitaryPair p q) (T : Representations.{0} G.pair) (hc : T.IsHarishChandra)
include hc

theorem rational : Rational (G.units T) := (External.hcDifferential G T hc).1

theorem space_eq (μ : Dominant p q) : G.space T μ = isotype (G.units T) μ :=
  ((External.hcDifferential G T hc).2 μ).1

theorem mult_eq (μ : Dominant p q) : G.multiplicity T μ = Module.finrank ℂ (G.hw T μ) :=
  ((External.hcDifferential G T hc).2 μ).2

def resolution (hc : T.IsHarishChandra) : Resolution (G.units T) :=
  Classical.choice (External.compactResolution (G.rational T hc))

theorem hw_le (μ : Dominant p q) : G.hw T μ ≤ G.space T μ :=
  (highest_le _ _).trans (G.space_eq T hc μ).ge

theorem occurs_iff_positive (μ : Dominant p q) :
    G.Occurs T μ ↔ 0 < G.multiplicity T μ := by
  let := T.admissible hc _ _ (G.rep μ).simple
  exact (G.rep μ).occurs_iff_finrank_pos T.coaction

theorem occurs_iff_highest (μ : Dominant p q) :
    G.Occurs T μ ↔ ∃ x ∈ G.hw T μ, x ≠ 0 := by
  let := G.finite_space T hc μ
  let := Submodule.finiteDimensional_of_le (G.hw_le T hc μ)
  rw [G.occurs_iff_positive T hc, G.mult_eq T hc, Module.finrank_pos_iff,
    Submodule.nontrivial_iff_ne_bot, Submodule.ne_bot_iff]

end UnitaryPair
end Upq
