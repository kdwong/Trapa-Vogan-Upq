import Upq.FixedNondegenerate
import Upq.AllColumns
import Upq.PolynomialDescent

/-! # Regularity on every compact multiplicity after propagation -/

noncomputable section
open ClassicalFPP
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular.Order.Realization
variable {n : ℕ} {A : Order n} {L : Space n} (F : A.Realization)
open Aux

theorem regular_of_full {t : ℝ} (h : ∀ y ∈ fixed F.E, y ∈ image F.E t) (hl : L.Rational) :
    A.Regular L t := by
  intro x hx he
  obtain ⟨S,hs⟩ := F.of_vector hl.defining hx
  have h₀ := ((hs.polynomial hl t).vanish hl.defining).mp he
  apply (hs.vanish hl.defining).mpr
  apply L.column_ext
  intro i v
  let u := fun j ↦ S (L.insertAt j v)
  have hu : u ∈ fixed F.E := fun j ↦ hs.lower.columns_fixed j v
  have hv : Aux.total (Aux.P F.E t) u = 0 := by
    funext j
    have ha := LinearMap.congr_fun h₀ (L.insertAt j v)
    rw [Space.auxiliary_apply,LinearMap.zero_apply] at ha
    exact ha
  have hz := total_injective (F.G.rational F.Y.Y F.Y.hc)
    (F.G.units_adjoint F.Y.Y F.H) F.nd h hu hv
  exact congrFun hz i

theorem regular_of_covered {t : ℝ} {v : F.Y.Y.V} (hv : v ∈ covered F.E t)
    (hn : v ≠ 0) (hl : L.Rational) : A.Regular L t :=
  F.regular_of_full (full_image F.Y.simple hv hn) hl

end Upq.Angular.Order.Realization
