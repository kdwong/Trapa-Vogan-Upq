import Upq.InterleavedBlocks
import Upq.ProductInequalities
import Upq.TwoColumnSign

/-! # Sign comparison for the tensor product at a marked row -/

noncomputable section
open LinearMap
open scoped TensorProduct
namespace Upq.Angular.Sides
open Interlacing
variable {n a b : ℕ} {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [InnerProductSpace ℂ V] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {S : Sides n a b} {A : Order n} {π : Fin a → Module.End ℂ V} {ρ : Fin b → Module.End ℂ W}
    {s : Side V} {t : Side W} {x : Row} {D R : Rows} {H : Module.End ℂ V} {J : Module.End ℂ W}
    {G : Module.End ℂ (Double (V ⊗[ℂ] W))}

theorem mixed_sign (h : Opposition.LowerCut A x D R) (hc : A.CutAt x.γ S.mark) (k : Fin b)
    (hl : (S.L A).RadialBlocks π s.hi s.lo (s.cas+1) (S.L A).ν ((S.L A).offset (-x.γ)))
    (hr : (S.R A).RadialBlocks ρ t.hi t.lo (t.cas+1) (S.R A).ν ((S.R A).offset x.γ))
    (hs : s.Signs H x.radius) (ht : t.Signs J x.radius) (hb : (t.cas-1).IsPositive)
    (he : ∀ z, TensorProduct.map H J z = 0 → G ((S.mixed A π ρ s t).second z) = 0)
    (hg : G.IsSymmetric) (hk : (G*(S.mixed A π ρ s t).K).IsSymmetric)
    (hf : (G * A.radialReturn (S.both π ρ) (S.mixed A π ρ s t).K
      A.ν (A.distance x.γ) x.radius).IsPositive) :
    (adjoint direct ∘ₗ G ∘ₗ direct).IsPositive := by
  have hv := h.radius hc k
  let Q := S.orderProj A π ρ
  exact (order_triangular hl hr).sign (mixed_blocks hc hl hr)
    A.nonnegative (A.distance_ge x.γ) (fun _ _ ↦ h.present.ordered)
    (lt_of_lt_of_le zero_lt_one hv) h.regular (Side.total_onto hs Q hb)
    (Side.total_positive hs ht Q) (Hermitian.positive_tensor hs.form ht.form)
    (Side.paired_positive hs ht Q) (Side.combined_positive hs ht Q hv) he hg hk hf

end Upq.Angular.Sides
