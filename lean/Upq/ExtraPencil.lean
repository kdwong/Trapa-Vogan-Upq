import Upq.ExtraExchange
import Upq.ExtraRadical
import Upq.SubspaceMetric
import Upq.ProjectedPositive
import Upq.FusionHermitian

/-! # The weighted pencil on tensors symmetric in all but one position -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {d n : ℕ} {H : Module.End ℂ V}
namespace Fusion
variable {J : Fin (d+1) → Fin (d+1) → Module.End ℂ V}
    {B : Fin (d+1) → ℝ → Module.End ℂ V} (h : Fusion H J B)

variable [FiniteDimensional ℂ V]
open Set


def S : Module.End ℂ (Fixed (tail J)) :=
  (laterProduct B).restrict (fun _ hx ↦ h.later_fixed hx)

def E : Module.End ℂ (Fixed (tail J)) :=
  (extraSum J).restrict (fun _ hx ↦ h.extra_fixed_sum hx)

def C (t : ℝ) : Module.End ℂ (Fixed (tail J)) :=
  (B 0 (-t)).restrict (fun _ hx ↦ h.extra_fixed hx _)

include h

theorem later_positive : (compress (Fixed (tail J)) H * h.S).IsPositive :=
  restrict_positive _ (fun _ hx _ hy ↦ h.laterFamily.hermitian hx hy)
    (fun _ hx ↦ h.laterFamily.nonnegative hx)

theorem pencil_extra (hr : ∀ t ∈ Ioo (0:ℝ) 1, Function.Injective (B 0 (-t))) :
    WeightedPencil (compress (Fixed (tail J)) H) h.S (-h.E) h.C := by
  refine ⟨(compress_nonnegative _ h.metric.1).mpr (fun x _ ↦ h.metric.2 x),
    h.later_positive,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [C,neg_zero]
    exact restrict_positive _ (fun x _ y _ ↦ (h.positive 0).1 x y)
      (fun x _ ↦ (h.positive 0).2 x)
  · intro x y
    simp only [Module.End.mul_apply,LinearMap.neg_apply,map_neg,inner_neg_left,inner_neg_right,
      compress_form,compress_right]
    exact congrArg Neg.neg (h.extra_symmetric x.val y.val)
  · rintro _ ⟨x,rfl⟩ he
    have hz := compress_zero h.metric he
    change H (B 0 (-0) (laterProduct B x.val)) = 0 at hz
    rw [neg_zero] at hz
    rw [square,pairRe,Module.End.mul_apply,LinearMap.neg_apply,map_neg,inner_neg_left,compress_form]
    change (-⟪H (extraSum J (laterProduct B x.val)),laterProduct B x.val⟫_ℂ).re = 0
    rw [h.extra_orthogonal x.property hz,neg_zero,Complex.zero_re]
  · exact fun t ↦ restrict_symmetric _ (fun x _ y _ ↦ h.adj 0 (-t) x y)
  · have hh : Continuous (fun p : ℝ × Fixed (tail J) ↦ B 0 (-p.1) p.2.val) :=
      (h.cont 0).comp (continuous_fst.neg.prodMk (continuous_subtype_val.comp continuous_snd))
    exact hh.subtype_mk (fun p ↦ h.extra_fixed p.2.property _)
  · intro t ht x y he
    exact Subtype.ext (hr t ht (congrArg Subtype.val he))
  · intro t x
    simp only [pencil_apply,LinearMap.neg_apply,sub_neg_eq_add]
    exact Subtype.ext (h.extra_exchange x.property t)

end Fusion
end Upq.Hermitian
