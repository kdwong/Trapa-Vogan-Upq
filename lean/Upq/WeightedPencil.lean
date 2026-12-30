import Upq.GramTransfer

/-! # The interchange identity on a space with a semidefinite metric -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {M J : Module.End ℂ V} {B : ℝ → Module.End ℂ V} {F : V →ₗ[ℂ] W}
variable {H : Module.End ℂ V} {N K : Module.End ℂ W} {D : ℝ → Module.End ℂ W}

structure WeightedPencil (H M J : Module.End ℂ V) (B : ℝ → Module.End ℂ V) : Prop where
  metric : H.IsPositive
  positive : (H*M).IsPositive
  initial : (H*B 0).IsPositive
  swap : (H*J).IsSymmetric
  zero : ∀ p ∈ M.range, H (B 0 p) = 0 → square (H * J) p = 0
  adj : ∀ t, (H*B t).IsSymmetric
  cont : Continuous fun p : ℝ × V ↦ B p.1 p.2
  regular : ∀ t ∈ Ioo (0:ℝ) 1, Function.Injective (B t)
  exchange : ∀ t x, pencil J t (M (B t x)) = B t (M (pencil J t x))

namespace WeightedPencil
variable (h : WeightedPencil H M J B)
include h

theorem reduced (hs : Function.Surjective F) (hf : ∀ x y, ⟪F x,F y⟫_ℂ = ⟪H x,y⟫_ℂ)
    (hn : N.IsSymmetric) (hk : K.IsSymmetric) (hd : ∀ t, (D t).IsSymmetric)
    (en : ∀ x, N (F x) = F (M x)) (ek : ∀ x, K (F x) = F (J x))
    (ed : ∀ t x, D t (F x) = F (B t x)) :
    Interchange N K D := by
  refine ⟨transfer_positive hs hf en hn h.positive,hk,hd,transfer_continuous hs ed h.cont,?_,
    fun t h' ↦ transfer_injective hs (ed t) (h.regular t h'),
    transfer_positive hs hf (ed 0) (hd 0) h.initial,?_⟩
  · intro t x
    obtain ⟨y,rfl⟩ := hs x
    have eq (v) : pencil K t (F v) = F (pencil J t v) := by
      rw [pencil_apply,pencil_apply,ek,map_sub,map_smul]
    rw [ed,en,eq,eq,en,ed,h.exchange]
  · rintro _ ⟨x,rfl⟩ he
    obtain ⟨y,rfl⟩ := hs x
    rw [en,ed] at he
    rw [en,square,pairRe,ek,hf]
    apply h.zero _ (mem_range_self _ y)
    apply ext_inner_right ℂ
    intro z
    rw [← hf,he,inner_zero_left,inner_zero_left]

end WeightedPencil
end Upq.Hermitian
