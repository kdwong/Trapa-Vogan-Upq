import Upq.WeightedPencil

/-! # A positive product on the original space, with a possibly singular form -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {M J : Module.End ℂ V} {B : ℝ → Module.End ℂ V} {F : V →ₗ[ℂ] W}
variable {H : Module.End ℂ V} {N K : Module.End ℂ W} {D : ℝ → Module.End ℂ W}

structure TwoFactors (H M J : Module.End ℂ V) (B : ℝ → Module.End ℂ V) : Prop where
  metric : H.IsPositive
  positive : (H*M).IsPositive
  initial : (H*B 0).IsPositive
  swap : (H*J).IsSymmetric
  twice : ∀ x, J (J x) = x
  zero : ∀ x, B 0 x = J (M (J x))
  adj : ∀ t, (H*B t).IsSymmetric
  cont : Continuous fun p : ℝ × V ↦ B p.1 p.2
  regular : ∀ t ∈ Ioo (0:ℝ) 1, Function.Injective (B t)
  exchange : ∀ t x, pencil J t (M (B t x)) = B t (M (pencil J t x))
  reverse : ∀ x, M (B 1 (x + J x)) = B 1 (M x) + J (B 1 (M x))

namespace TwoFactors
variable (h : TwoFactors H M J B)
include h

omit [FiniteDimensional ℂ V] in
/-- The involution identity implies the vanishing condition for the pencil. -/
theorem weighted : WeightedPencil H M J B := by
  refine ⟨h.metric,h.positive,h.initial,h.swap,?_,h.adj,h.cont,h.regular,h.exchange⟩
  rintro _ ⟨x,rfl⟩ e
  rw [h.zero] at e
  have hz : ⟪H (J (M (J (M x)))),J x⟫_ℂ = 0 := by rw [e,inner_zero_left]
  change ⟪(H*J) (M (J (M x))),J x⟫_ℂ = 0 at hz
  rw [h.swap,Module.End.mul_apply,h.twice,
    ← h.metric.1] at hz
  change ⟪(H*M) (J (M x)),x⟫_ℂ = 0 at hz
  rw [h.positive.1,Module.End.mul_apply,← h.metric.1] at hz
  exact congrArg Complex.re hz

theorem reduced (hs : Function.Surjective F) (hf : ∀ x y, ⟪F x,F y⟫_ℂ = ⟪H x,y⟫_ℂ)
    (hn : N.IsSymmetric) (hk : K.IsSymmetric) (hd : ∀ t, (D t).IsSymmetric)
    (en : ∀ x, N (F x) = F (M x)) (ek : ∀ x, K (F x) = F (J x))
    (ed : ∀ t x, D t (F x) = F (B t x)) :
    (N * D 1 * (1 + K)).IsPositive := by
  have ht (x : W) : K (K x) = x := by
    obtain ⟨y,rfl⟩ := hs x
    rw [ek,ek,h.twice]
  have he := h.weighted.reduced hs hf hn hk hd en ek ed
  apply two_product he ht
  intro x y
  obtain ⟨v,rfl⟩ := hs x
  change ⟪N (D 1 (F v + K (F v))), y⟫_ℂ = ⟪F v, N (D 1 (y + K y))⟫_ℂ
  rw [ek,← map_add,ed,en,h.reverse,map_add,← ek,← ed,← en]
  rw [inner_add_left,hk,hd,hd,hn,hn,map_add,map_add,inner_add_right]

end TwoFactors
end Upq.Hermitian
