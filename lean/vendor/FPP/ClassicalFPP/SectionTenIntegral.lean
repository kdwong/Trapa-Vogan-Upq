import ClassicalFPP.CompactCoalgebraDecomposition
import ClassicalFPP.CompactHomAveraging
import SharedGK.ParabolicPairs.InductionPairs

/-! Linear reductivity and invariant integration on the coordinate algebra. -/
noncomputable section
open WithConv
open scoped TensorProduct RingTheory.LinearMap
namespace ClassicalFPP.SectionTen
open RationalComodule CompactHecke ABPTV
set_option maxHeartbeats 900000

variable {B B' : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing B'] [HopfAlgebra ℂ B']

def leftTranslate (k : Points B) : B →ₗ[ℂ] B :=
  (LinearMap.tensorComponent k.ofConv.toLinearMap).comp
    ((TensorProduct.comm ℂ B B).toLinearMap.comp Coalgebra.comul)

theorem leftTranslate_eval (k l : Points B) (a : B) :
    l.ofConv (leftTranslate k a) = (k * l).ofConv a := by
  change _ = (toConv (k * l).ofConv.toLinearMap).ofConv a
  rw [AlgHom.toLinearMap_convMul, LinearMap.convMul_apply]
  change l.ofConv (LinearMap.tensorComponent k.ofConv.toLinearMap
    (TensorProduct.comm ℂ B B (Coalgebra.comul a))) = _
  generalize Coalgebra.comul (R := ℂ) a = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp [LinearMap.tensorComponent_tmul]

private theorem conv_eval (x y : B →ₗ[ℂ] ℂ) (a : B) :
    (toConv x * toConv y).ofConv a =
      x (LinearMap.tensorComponent y (Coalgebra.comul a)) := by
  rw [LinearMap.convMul_apply]
  generalize Coalgebra.comul (R := ℂ) a = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [LinearMap.tensorComponent_tmul, mul_comm]

private theorem conv_translate (k : Points B) (y : B →ₗ[ℂ] ℂ) (a : B) :
    k.ofConv (LinearMap.tensorComponent y (Coalgebra.comul a)) = y (leftTranslate k a) := by
  change _ = y (LinearMap.tensorComponent k.ofConv.toLinearMap
    (TensorProduct.comm ℂ B B (Coalgebra.comul a)))
  generalize Coalgebra.comul (R := ℂ) a = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [LinearMap.tensorComponent_tmul, mul_comm]

theorem integral_iff (hB : AlgebraicPointsSeparate B) (y : B →ₗ[ℂ] ℂ) :
    IsLeftIntegral (toConv y) ↔ ∀ k : Points B, ∀ a, y (leftTranslate k a) = y a := by
  constructor
  · intro h k a
    have e := h (toConv k.ofConv.toLinearMap)
    rw [← conv_translate, ← AlgHom.toLinearMap_apply, ← conv_eval, e]
    simp
  intro h f
  apply WithConv.ext
  apply LinearMap.ext
  intro a
  have he : LinearMap.tensorComponent y (Coalgebra.comul a) = y a • (1 : B) := by
    apply hB
    intro k
    exact (conv_translate (toConv k) y a).trans ((h _ _).trans (by simp))
  change (toConv f.ofConv * toConv y).ofConv a = f.ofConv 1 * y a
  rw [conv_eval,he,map_smul,smul_eq_mul,mul_comm]

/-- Linear reductivity is equivalent to the existence of an invariant
linear functional taking the value one on the constant function one. -/
theorem reductive_iff_integral (hB : AlgebraicPointsSeparate B) :
    IsLinearlyReductive.{0} B ↔
      ∃ y : B →ₗ[ℂ] ℂ, y 1 = 1 ∧ ∀ k : Points B, ∀ a, y (leftTranslate k a) = y a := by
  constructor
  · intro h
    obtain ⟨D⟩ := nonempty_finiteCoalgebraDecomposition hB h
    let _ := D.decidable
    exact ⟨(localUnit D.summand D.internal {D.trivial}).val.ofConv,
      integralAtTrivial_one D.summand D.internal D.trivial D.trivial_eq,
      (integral_iff hB _).mp (integralAtTrivial_left D.summand D.internal D.trivial D.trivial_eq)⟩
  rintro ⟨y,hy,hi⟩
  exact isLinearlyReductive_of_normalizedIntegral hB (toConv y) ((integral_iff hB y).mpr hi) hy

/-- A unital linear map commuting with left translations transports a
normalized integral from the quotient to the covering group. -/
theorem reductive_of_mean (hB : AlgebraicPointsSeparate B) (hB' : AlgebraicPointsSeparate B')
    (p : Points B' →* Points B) (T : B' →ₗ[ℂ] B) (hT : T 1 = 1)
    (ht : ∀ k a, T (leftTranslate k a) = leftTranslate (p k) (T a))
    (h : IsLinearlyReductive.{0} B) : IsLinearlyReductive.{0} B' := by
  obtain ⟨y,hy,hi⟩ := (reductive_iff_integral hB).mp h
  refine (reductive_iff_integral hB').mpr ⟨y.comp T, by rw [LinearMap.comp_apply,hT,hy], ?_⟩
  intro k a
  rw [LinearMap.comp_apply, ht, hi]
  rfl

end ClassicalFPP.SectionTen
