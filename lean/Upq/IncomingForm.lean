import Upq.MixedSign

/-! # Hypotheses on the old form pulled back to the two columns -/

noncomputable section
open LinearMap
open scoped TensorProduct InnerProductSpace
namespace Upq.Angular
open Interlacing
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]

structure Incoming (A : Order n) (x : Row) (π : Fin n → Module.End ℂ (Double E))
    (p : Interlacing (Module.End ℂ E)) (B : Module.End ℂ E) (G : Module.End ℂ (Double E)) :
    Prop where
  radical : ∀ z, B z = 0 → G (p.second z) = 0
  symmetric : G.IsSymmetric
  paired : (G*p.K).IsSymmetric
  return_sign : (G * A.radialReturn π p.K A.ν (A.distance x.γ) x.radius).IsPositive

omit [FiniteDimensional ℂ E] in
def DirectSign (G : Module.End ℂ (Double E)) : Prop :=
  ∀ z : E, 0 ≤ (⟪G (direct z),direct z⟫_ℂ).re

theorem direct_of_positive {G : Module.End ℂ (Double E)}
    (h : (adjoint direct ∘ₗ G ∘ₗ direct).IsPositive) : DirectSign G := by
  intro z
  have e := h.2 z
  rw [comp_apply,comp_apply,adjoint_inner_left] at e
  exact e

namespace Sides
variable {a b : ℕ} {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [InnerProductSpace ℂ V] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {S : Sides n a b} {A : Order n} {π : Fin a → Module.End ℂ V} {ρ : Fin b → Module.End ℂ W}
    {s : Side V} {t : Side W} {x : Row} {D R : Rows} {H : Module.End ℂ V} {J : Module.End ℂ W}
    {G : Module.End ℂ (Double (V ⊗[ℂ] W))}

theorem incoming_sign (h : Opposition.LowerCut A x D R) (hc : A.CutAt x.γ S.mark) (k : Fin b)
    (hl : (S.L A).RadialBlocks π s.hi s.lo (s.cas+1) (S.L A).ν ((S.L A).offset (-x.γ)))
    (hr : (S.R A).RadialBlocks ρ t.hi t.lo (t.cas+1) (S.R A).ν ((S.R A).offset x.γ))
    (hs : s.Signs H x.radius) (ht : t.Signs J x.radius) (hb : (t.cas-1).IsPositive)
    (hg : Incoming (E := V ⊗[ℂ] W) A x (S.both π ρ) (S.mixed A π ρ s t) (TensorProduct.map H J) G) :
    DirectSign (E := V ⊗[ℂ] W) G :=
  direct_of_positive (E := V ⊗[ℂ] W) (G := G) (mixed_sign (V := V) (W := W) (G := G) h hc k hl hr hs ht hb hg.radical hg.symmetric
    hg.paired hg.return_sign)

end Sides
end Upq.Angular
