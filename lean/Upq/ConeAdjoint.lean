import Upq.ConeAxes
import Upq.InductionSpace

/-! # The compact adjoint identities on the upper unitary factor -/

noncomputable section
open ClassicalFPP Module
open scoped ComplexConjugate
namespace Upq.Picture
open Angular Angular.Order Angular.Cone
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}
    {γ : Weight n} {C : Picture G T γ} {P : InductionSpace G T} {a : Axes p n}

open MeasureTheory

theorem Averaged.symm (h : C.Averaged) : C.metric.IsSymm := by
  obtain ⟨μ,_,hμ⟩ := h
  constructor
  intro x y
  change conj (C.metric x y) = C.metric y x
  rw [(hμ x y).2,(hμ y x).2,← integral_conj]
  simp only [map_mul,starRingEnd_self_apply,mul_comm]

/-- The compact infinitesimal actions on all members have the same adjoints. -/
theorem upper_adjoint (h : ∀ ν σ Z x y, C.metric (P.lie (ordered ν σ) Z x) y =
    C.metric x (-(P.lie (ordered (-ν) σ) (G.context.conjugation.lie Z) y)))
    (s : Signed n) (i j : Fin p) (x y : T.V) :
    C.metric (G.units (P.member s) (.inl i) (.inl j) x) y =
      C.metric x (G.units (P.member s) (.inl j) (.inl i) y) := by
  let t := ordered (0 : Fin n → ℝ) 1
  have he := h 0 1 (G.coords.generatorUnit (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j))) x y
  have hs (k : Fin p) : UnitaryMatrixCoordinates.rowSign p n (finSumFinEquiv (.inl k)) = 1 := by
    simp [UnitaryMatrixCoordinates.rowSign,UnitarySection.row]
  rw [neg_zero,G.coords.conjugate_generator,hs,hs,one_mul,neg_one_smul,map_neg (P.lie (ordered 0 1)),
    LinearMap.neg_apply,neg_neg] at he
  rw [P.diagonal s (.inl i) (.inl j) rfl,P.diagonal s (.inl j) (.inl i) rfl,
    ← P.diagonal t (.inl i) (.inl j) rfl,← P.diagonal t (.inl j) (.inl i) rfl]
  exact he

end Upq.Picture
end
