import ClassicalFPP.RationalFirstLevel
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Occurrence is positivity of a finite rational compact multiplicity. -/

noncomputable section
open TauCeti.Comodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

namespace RationalComodule

/-- A finite rational intertwiner space has positive dimension exactly
when it contains a nonzero intertwiner. -/
theorem hom_finrank_pos_iff
    {A V W : Type*} [CommRing A] [HopfAlgebra ℂ A]
    [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    (c : TauCeti.Comodule ℂ A V) (d : TauCeti.Comodule ℂ A W) :
    letI := c
    letI := d
    ∀ [Module.Finite ℂ (Hom ℂ A V W)],
      (0 < Module.finrank ℂ (Hom ℂ A V W) ↔ ∃ f : Hom ℂ A V W, f ≠ 0) := by
  letI := c
  letI := d
  intro hfinite
  let T := Hom ℂ A V W
  letI : AddCommGroup T := Module.addCommMonoidToAddCommGroup ℂ
  exact Module.finrank_pos_iff_exists_ne_zero

end RationalComodule

namespace CompactType

/-- Compact occurrence is positivity of its finite rational multiplicity. -/
theorem occurs_iff_finrank_pos
    {A₀ V : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀] [AddCommGroup V] [Module ℂ V]
    (τ : CompactType A₀) (c : RationalRepresentation A₀ V) :
    letI := τ.action
    letI := c
    ∀ [Module.Finite ℂ (Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin τ.dim → ℂ) V)],
      (τ.Occurs c ↔ 0 < Module.finrank ℂ (Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin τ.dim → ℂ) V)) := by
  letI := τ.action
  letI := c
  intro hfinite
  have hne : τ.Occurs c ↔ ∃ f : Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin τ.dim → ℂ) V, f ≠ 0 := by
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨f, fun hz ↦ hf (congrArg Hom.toLinearMap hz)⟩
    · rintro ⟨f, hf⟩
      exact ⟨f, fun hz ↦ hf (Hom.toLinearMap_injective hz)⟩
  let T := Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin τ.dim → ℂ) V
  letI : AddCommGroup T := Module.addCommMonoidToAddCommGroup ℂ
  exact hne.trans (Module.finrank_pos_iff_exists_ne_zero (R := ℂ) (M := T)).symm

end CompactType
end ClassicalFPP
