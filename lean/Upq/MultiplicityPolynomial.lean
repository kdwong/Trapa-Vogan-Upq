import Upq.PolynomialMap
import Upq.EvaluatedPolynomial
import Upq.PictureProduct
import Upq.TriangleWeights

/-! # Proposition 6.1. The polynomial on compact multiplicities -/

noncomputable section
open ClassicalFPP Finset
open scoped InnerProductSpace
namespace Upq.Picture
open Angular
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
    {A : Order n} {C : Picture G T A.γ} {L : Space n}
    {S R : L.Bundle →ₗ[ℂ] T.V} {x y : L.Bundle} {a : Axes p n}

/-- The multiplicity polynomial, with an arbitrary integral determinant twist. -/
theorem Represents.shifted {r : ℤ} {γ : Angular.Weight n} {C : Picture G T γ}
    (f : a.Differential (G.units T) (Angular.translate A.γ r) A.ν A.σ C.ev)
    (hl : L.Rational) (hs : C.Represents (L := L.defining) S x) (z : ℝ) :
    C.Represents (L := L.defining) (L.auxiliary (G.units T) (z+(r:ℝ)/2) S) (A.P L z x) := by
  refine ⟨hs.1.auxiliary (G.matrix_units T) (z+(r:ℝ)/2),A.P_weight hl z hs.2.1,?_⟩
  have hx (i : Fin n) (v : L.V) : C.ev (L.columns S i v) = ⟪L.component i x,v⟫_ℂ :=
    (hs.2.2 (L.insertAt i v)).trans (L.insert_inner i x v)
  intro v
  change C.ev (L.auxiliary (G.units T) (z+(r:ℝ)/2) S v) = ⟪A.P L z x,v⟫_ℂ
  rw [← L.decompose v,map_sum,map_sum,inner_sum]
  apply sum_congr rfl
  intro i _
  rw [Space.auxiliary,Space.combine_insert,Space.insert_inner]
  exact f.translated_polynomial (G.matrix_units T) hl hs.1.columns hs.1.columns_fixed hx _ _ z

variable (f : a.Differential (G.units T) A.γ A.ν A.σ C.ev)
    (hl : L.Rational)
include f hl

/-- The matrix of (31) on the inducing multiplicity space is (32). -/
theorem Represents.polynomial (hs : C.Represents (L := L.defining) S x) (z : ℝ) :
    C.Represents (L := L.defining) (L.auxiliary (G.units T) z S) (A.P L z x) := by
  simpa only [Int.cast_zero,zero_div,add_zero] using hs.shifted f.zero_origin hl z

/-- The full sesquilinear identity, before division by the radical. -/
theorem OnWeights.polynomial {J : Module.End ℂ T.V}
    (h : C.OnWeights J A.word) (hc : C.Reciprocity)
    (hs : C.Represents (L := L.defining) S x) (hr : C.Represents (L := L.defining) R y)
    (z : ℝ) :
    tracePair L.defining (C.Pair J) S (L.auxiliary (G.units T) z R) =
      ⟪A.H L.defining (A.P L z y),x⟫_ℂ := by
  rw [Order.H,Order.operator_eq]
  exact h.trace hc hl.defining hs (hr.polynomial f hl z)

end Upq.Picture
