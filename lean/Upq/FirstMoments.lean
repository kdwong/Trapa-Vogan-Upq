import Upq.EndpointTransfer
import Upq.LiftImage
import Upq.MomentSquare

/-! # Equation (68) at the upper endpoint and the two cyclicity assertions -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {A : Order n} {B : Order (n+1)} {M : Space (n+1)} {L : Space n}
  {D : Rows} {x : Row} {j k : Fin (n+1)}
namespace Order
open Hermitian
variable {δ : Weight n} (ha : A.Presents D) (hb : AtMost x.γ D)
    (hs : (A.prepend x k).Presents (x ::ₘ D)) (F : L.HeadFace M x.γ)
    (hl : L.Simple δ) (hm : M.Simple (frontWeight δ x.γ))

include hl hm ha hb hs

theorem first_moments :
    MomentExtension (L.defining.weight A.γ) (M.defining.weight (A.prepend x k).γ)
      (A.H L.defining) (L.K x.γ) (A.P L (x.u+1)) (A.increment L x.γ x.u)
      ((A.prepend x k).H M.defining) ((A.prepend x k).P M x.u) F.lift := by
  have hb' (i) : A.γ i ≤ x.γ := hb (A.row i) (ha.1 ▸ A.mem_rows i)
  have ht : AtMost x.γ (x ::ₘ D) := atMost_cons.mpr ⟨le_rfl,hb⟩
  refine ⟨cyclic_shift ha hb hl.rational (x.u+1) (2*(x.u:ℂ)-x.γ),?_,
    fun _ hp ↦ Space.K_weight hl.rational hp _,
    fun _ ↦ increment_weight hl.rational _ _,fun _ ↦ lift_weight hl.rational hm.rational x k F,
    fun _ ↦ (A.prepend x k).P_weight hm.rational _,compatible_increment ha hl.rational _ _,
    fun _ hp _ hq ↦ polynomial_adjoint hs hm.rational hp hq _,?_⟩
  · intro U hu hf hq
    apply cyclic_weight hs ht hm.rational x.u U hu _ hq
    intro v hv
    rw [prepend_γ] at hv
    obtain ⟨p,hp,he⟩ := F.K_image hl hm hv
    exact he ▸ hf p hp
  · intro p hp q hq m
    exact endpoint_moments F hl.rational hm.rational hs hb' ha hp hq
      (Or.inl ⟨rfl,by unfold Row.γ; omega⟩) m

omit hl hm ha hb hs in
theorem lift_square (hl : L.Rational) (hm : M.Rational)
    (hs : (A.prepend x k).Presents (x ::ₘ D)) (hb : ∀ i, A.γ i ≤ x.γ)
    {p : L.Bundle} (hp : p ∈ L.defining.weight A.γ) :
    square ((A.prepend x k).H M.defining) (F.lift p) =
    square (A.H L.defining * L.K x.γ) p + square (A.H L.defining) (L.K x.γ p) := by
  have hh : (A.prepend x k).H M.defining (F.lift p) = F.lift (A.H L.defining p) :=
    A.head_H x k (F.defining hl hm) hl.defining hm.defining hs hb _ hp
  rw [square,pairRe,hh,F.lift_apply,F.lift_apply,F.pair_inner hm,inner_neg_left,inner_neg_right,
    neg_neg,← Space.K_opposition hl,Complex.add_re]
  rfl

end Order
end Upq.Angular
