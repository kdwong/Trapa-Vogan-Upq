import Upq.TriangularEvaluation
import Upq.TrianglePairing

/-! # Equation (32) for all columns satisfying compact equivariance -/

noncomputable section
open Finset
open scoped InnerProductSpace
namespace Upq.Axes.Differential
open Column Angular
variable {p n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {E : Compact.Action p n V}
    {a : Axes p n} {A : Order n} {ev : V →ₗ[ℂ] ℂ} {L : Space n}
    {S : Column n L.V V} {x : L.Bundle}

theorem translated_polynomial {r : ℤ} {L : Space n} {S : Column n L.V V} {x : L.Bundle}
    (f : a.Differential E (Angular.translate A.γ r) A.ν A.σ ev) (h : TensorPair.MatrixUnits E)
    (hl : L.Rational) (he : Equivariant (D E) L.E S) (hf : ∀ j v, FixedUpper E (S j v))
    (hx : ∀ i v, ev (S i v) = ⟪L.component i x,v⟫_ℂ) (i : Fin n) (v : L.V) (z : ℝ) :
    ev (act (quad E (offset p n - (z + (r:ℝ)/2))) 0 S i v) =
      ⟪L.component i (A.P L z x),v⟫_ℂ := by
  let R := act (a.Y E) ((offset p n - (z + (r:ℝ)/2) : ℝ) : ℂ) S
  have hR (j : Fin n) (w : L.V) :
      ev (R j w) = -⟪L.component j (A.T L z x),w⟫_ℂ := by
    rw [A.pairing_T hl,neg_neg]
    unfold R
    rw [f.translated_Y (under_diagonal he hf) j w z]
    simp only [hx]
  rw [f.factor h hf,f.translated_X (transformed_Y h he hf ((offset p n - (z + (r:ℝ)/2) : ℝ) : ℂ)) i v z,Order.P,Module.End.mul_apply,A.pairing_U hl]
  change (((A.row i).u : ℂ) - z) * ev (R i v) +
    (∑ j, if A.earlier j i then ev (R j (L.E i j v)) else 0) = _
  simp only [hR,mul_neg,neg_add,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  split <;> simp

theorem polynomial (f : a.Differential E A.γ A.ν A.σ ev) (h : TensorPair.MatrixUnits E)
    (hl : L.Rational) (he : Equivariant (D E) L.E S) (hf : ∀ j v, FixedUpper E (S j v))
    (hx : ∀ i v, ev (S i v) = ⟪L.component i x,v⟫_ℂ) (i : Fin n) (v : L.V) (z : ℝ) :
    ev (act (quad E (offset p n - z)) 0 S i v) =
      ⟪L.component i (A.P L z x),v⟫_ℂ := by
  simpa only [Int.cast_zero, zero_div, add_zero] using
    f.zero_origin.translated_polynomial h hl he hf hx i v z

end Upq.Axes.Differential
