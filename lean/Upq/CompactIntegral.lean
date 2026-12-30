import Upq.CompactFrobenius
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The probability Haar integral and the trace on compact multiplicities -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace Upq
open Angular
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
  {γ : Angular.Weight n} {L : Space n}

/-- Integration of an integral compact differential to a unitary
representation. Every intertwiner of differentials is equivariant for
the connected compact group. -/
axiom External.integrateLower (G : UnitaryPair p n) (T : Representations.{0} G.pair)
    (ht : T.IsHarishChandra) (hl : L.Rational) (k : G.K) :
    ∃ U : L.V ≃ₗᵢ[ℂ] L.V, ∀ S, LowerMap L (G.units T) S →
      ∀ v, atPoint (G.points k).ofConv T.coaction (S v) = S (U v)

namespace Picture
variable (C : Picture G T γ)

def value (x : T.V) (k : G.K) : ℂ := C.ev (atPoint (G.points k).ofConv T.coaction x)

def Averaged : Prop :=
  ∃ μ : Measure G.K, IsProbabilityMeasure μ ∧ ∀ x y,
    Integrable (fun k ↦ conj (C.value x k) * C.value y k) μ ∧
    C.metric x y = ∫ k, conj (C.value x k) * C.value y k ∂μ

variable {C} {S R : L.V →ₗ[ℂ] T.V} {x y : L.V}

theorem parseval (ht : T.IsHarishChandra) (hl : L.Rational)
    (hs : C.Represents S x) (hr : C.Represents R y) (k : G.K) :
    ∑ i, conj (C.value (S (stdOrthonormalBasis ℂ L.V i)) k) *
      C.value (R (stdOrthonormalBasis ℂ L.V i)) k = ⟪y,x⟫_ℂ := by
  obtain ⟨U,hU⟩ := External.integrateLower G T ht hl k
  have h := ((stdOrthonormalBasis ℂ L.V).map U).sum_inner_mul_inner y x
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  rw [value,value,hU _ hs.1,hU _ hr.1,hs.2.2,hr.2.2,inner_conj_symm,
    OrthonormalBasis.map_apply,mul_comm]

theorem trace_integral (hc : C.Averaged) (ht : T.IsHarishChandra) (hl : L.Rational)
    (hs : C.Represents S x) (hr : C.Represents R y) :
    tracePair L C.metric S R = ⟪y,x⟫_ℂ := by
  rw [tracePair_apply]
  obtain ⟨μ,hμ,he⟩ := hc
  let b := stdOrthonormalBasis ℂ L.V
  let f := fun i k ↦ conj (C.value (S (b i)) k) * C.value (R (b i)) k
  calc
    _ = ∑ i, ∫ k, f i k ∂μ := Finset.sum_congr rfl (fun i _ ↦ (he _ _).2)
    _ = ∫ k, ∑ i, f i k ∂μ :=
      (integral_finsetSum _ (fun i _ ↦ (he (S (b i)) (R (b i))).1)).symm
    _ = ∫ _k : G.K, ⟪y,x⟫_ℂ ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall (parseval ht hl hs hr))
    _ = ⟪y,x⟫_ℂ := by simp

end Picture
end Upq
