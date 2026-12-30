import Upq.CompactPairing

/-! # The compact spectrum of the given Harish–Chandra module -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule
namespace Upq.Datum
open Upq.Compact

variable (D : Datum)
set_option maxHeartbeats 750000

theorem rational : Rational D.unitAction := (External.compactDifferential D).1

theorem space_eq (μ : D.Weight) : D.G.space D.X μ = isotype D.unitAction μ :=
  ((External.compactDifferential D).2 μ).1

theorem lowest_line : Module.finrank ℂ (highest D.unitAction D.τ) = 1 :=
  (((External.compactDifferential D).2 D.τ).2.1).symm.trans D.mult

def resolution : Resolution D.unitAction := Classical.choice (External.compactResolution D.rational)

theorem space_pure (μ : D.Weight) : Pure D.unitAction μ (D.G.space D.X μ) := by
  rw [D.space_eq]
  exact ⟨isotype_stable _ _,le_rfl⟩

theorem no_highest {μ : D.Weight} (h : ¬ D.G.Occurs D.X μ) :
    highest D.unitAction μ = ⊥ := by
  have h₀ : D.G.space D.X μ = ⊥ := (D.G.rep μ).isotypic_eq_bot_of_absent D.X.coaction h
  rw [D.space_eq] at h₀
  exact bot_unique ((highest_le _ _).trans h₀.le)

theorem occurs_of_isotype {μ : D.Weight} {x : D.X.V} (h : x ∈ isotype D.unitAction μ) (hx : x ≠ 0) :
    D.G.Occurs D.X μ := by
  exact D.G.occurs_of_mem_space D.X (μ := μ) (by rwa [D.space_eq]) hx

/-- Orthogonality of two distinct highest weights, using the rational
compact form theorem of ClassicalFPP. -/
theorem isotype_orthogonal {μ ν : D.Weight} (hne : μ ≠ ν)
    {x y : D.X.V} (hx : x ∈ isotype D.unitAction μ) (hy : y ∈ isotype D.unitAction ν) :
    D.H.toForm x y = 0 :=
  D.G.orthogonal D.X D.hc D.H hne hx hy

theorem compact_adjoint (i j : Index D.p D.q) (hij : sign i = sign j) (x y : D.X.V) :
    D.H.toForm (D.unitAction i j x) y = D.H.toForm x (D.unitAction j i y) := by
  rw [D.unit_adjoint i j, hij, sign_sq, one_smul]

/-- A negative square on the isotypic component can be witnessed inside
a nonzero compact submodule on which the form is negative definite. -/
theorem negative_subspace {μ : D.Weight} (h : D.G.NegativeAt D.X D.H μ) :
    ∃ S : Submodule ℂ D.X.V, Pure D.unitAction μ S ∧ S ≠ ⊥ ∧
      ∀ x ∈ S, x ≠ 0 → (D.H.toForm x x).re < 0 :=
  D.G.negative_subspace D.X D.hc D.H h

end Upq.Datum
