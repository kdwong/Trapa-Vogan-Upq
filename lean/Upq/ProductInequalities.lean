import Upq.TensorFactors

/-! # Tensor product inequalities in equation (60) -/

noncomputable section
open LinearMap
open scoped TensorProduct
namespace Upq.Interlacing.Side
open Hermitian
variable {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
  [InnerProductSpace ℂ V] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

structure Signs (s : Side V) (H : Module.End ℂ V) (r : ℝ) : Prop where
  form : H.IsPositive
  casimir : s.cas.IsPositive
  paired : (H*s.cas).IsPositive
  polynomial : (H*s.poly r).IsPositive

variable {s : Side V} {t : Side W} {H : Module.End ℂ V} {J : Module.End ℂ W} {r : ℝ}
  (hs : s.Signs H r) (ht : t.Signs J r) (Q : Module.End ℂ (V ⊗[ℂ] W))

include hs ht

theorem total_positive : (s.pair t Q).S.IsPositive :=
  (positive_tensor hs.casimir isPositive_one).add (positive_tensor isPositive_one ht.casimir)

omit ht in
theorem total_onto (h : (t.cas - 1).IsPositive) :
    Function.Surjective (s.pair t Q).S := by
  let F := onLeft W s.cas + onRight V (t.cas-1)
  have hp : F.IsPositive :=
    (positive_tensor hs.casimir isPositive_one).add (positive_tensor isPositive_one h)
  have e : (s.pair t Q).S = F + ((1:ℝ):ℂ) • 1 := by
    simp only [S,pair,F,map_sub,map_one,Complex.ofReal_one,one_smul]
    abel
  rw [e]
  exact translate_onto zero_lt_one (fun x ↦ hp.2 x)

theorem paired_positive : (TensorProduct.map H J * (s.pair t Q).S).IsPositive := by
  change (TensorProduct.map H J *
    (TensorProduct.map s.cas 1 + TensorProduct.map 1 t.cas)).IsPositive
  rw [mul_add,← TensorProduct.map_mul,← TensorProduct.map_mul,mul_one,mul_one]
  exact (positive_tensor hs.paired ht.form).add (positive_tensor hs.form ht.paired)

theorem combined_positive (hr : 1 ≤ r) :
    (TensorProduct.map H J * (s.pair t Q).combined r).IsPositive := by
  rw [expansion,mul_add,mul_add,mul_smul_comm]
  simp only [← TensorProduct.map_mul]
  exact ((positive_tensor hs.polynomial ht.paired).add
    (positive_tensor hs.paired ht.polynomial)).add
      (nonnegative_multiple (positive_tensor hs.paired ht.paired) (by linarith))

end Upq.Interlacing.Side
