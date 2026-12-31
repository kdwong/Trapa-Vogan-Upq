import Upq.CompactEvaluation

/-! # Compact types and their differential highest spaces -/

noncomputable section
open ClassicalFPP
namespace Upq
open Upq.Compact
variable {p n q : ℕ}

theorem UnitaryPair.differential_decomposition (G : UnitaryPair p n)
    (T : Representations.{0} G.pair) : Rational (G.units T) ∧ ∀ μ : Dominant p n,
      G.space T μ = isotype (G.units T) μ ∧
      G.multiplicity T μ = Module.finrank ℂ (G.hw T μ) := by
  have he := G.agreement T
  have hs (S) : Stable (G.units T) S ↔ Stable (G.diff T.coaction) S := by
    unfold Stable
    exact forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun h ↦ by rw [he i j h]
  have hh (μ) : Compact.highest (G.units T) μ = Compact.highest (G.diff T.coaction) μ := by
    ext x
    exact forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun h ↦ by
      rw [he i j (same_row h)]
  have h := G.rational_diff T.coaction
  constructor
  · refine ⟨fun i j k l _ _ ↦ G.matrix_units T i j k l,?_,?_⟩
    · intro x
      obtain ⟨U,hu,hU,hf⟩ := h.finite x
      exact ⟨U,hu,(hs _).mpr hU,hf⟩
    · have hi : IntegralVector (G.units T) = IntegralVector (G.diff T.coaction) := by
        ext x; exact exists_congr fun z ↦ forall_congr' fun i ↦ by rw [he i i rfl]
      simpa only [hi] using h.integral
  intro μ
  have eq : isotype (G.units T) μ = isotype (G.diff T.coaction) μ := by
    unfold isotype
    simp only [hs,hh]
  rw [eq,UnitaryPair.hw,hh]
  exact G.compare T.coaction μ

theorem External.hcDifferential (G : UnitaryPair p n) (T : Representations.{0} G.pair)
    (_hc : T.IsHarishChandra) : Rational (G.units T) ∧ ∀ μ : Dominant p n,
      G.space T μ = isotype (G.units T) μ ∧
      G.multiplicity T μ = Module.finrank ℂ (G.hw T μ) :=
  G.differential_decomposition T

namespace External
open Upq.Compact TensorPair
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Highest weight theory for a rational GL(p) × GL(q) action and its
differential. The action on X is the given compact comodule action, whose
differential is the restriction of the ambient Lie action. -/
theorem compactDifferential (D : Datum) :
    Rational D.unitAction ∧ ∀ μ : D.Weight,
      D.G.space D.X μ = isotype D.unitAction μ ∧
      D.G.multiplicity D.X μ = Module.finrank ℂ (highest D.unitAction μ) ∧
      FiniteDimensional ℂ (D.G.space D.X μ) := by
  obtain ⟨hr, h⟩ := hcDifferential D.G D.X D.hc
  exact ⟨hr, fun μ ↦ ⟨(h μ).1, (h μ).2, D.G.finite_space D.X D.hc μ⟩⟩

end External
end Upq
