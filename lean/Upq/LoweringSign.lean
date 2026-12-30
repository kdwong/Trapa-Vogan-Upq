import Upq.ColumnPullback

/-! # Descent of the sign to a single direct lowering -/

noncomputable section
open LinearMap
open scoped TensorProduct InnerProductSpace
namespace Upq.Angular
open Interlacing
variable {n : ℕ} {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [FiniteDimensional ℂ U] {F : Module.End ℂ U}
namespace Sides
variable {a b : ℕ} {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [InnerProductSpace ℂ V] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {S : Sides n a b} {A : Order n} {π : Fin a → Module.End ℂ V} {ρ : Fin b → Module.End ℂ W}
    {s : Side V} {t : Side W} {x : Row} {D R : Rows} {H : Module.End ℂ V} {J : Module.End ℂ W}
    {Φ : Double (V ⊗[ℂ] W) →ₗ[ℂ] U}

theorem form_sign (h : Opposition.LowerCut A x D R) (hc : A.CutAt x.γ S.mark) (k : Fin b)
    (hl : (S.L A).RadialBlocks π s.hi s.lo (s.cas+1) (S.L A).ν ((S.L A).offset (-x.γ)))
    (hr : (S.R A).RadialBlocks ρ t.hi t.lo (t.cas+1) (S.R A).ν ((S.R A).offset x.γ))
    (hs : s.Signs H x.radius) (ht : t.Signs J x.radius) (hb : (t.cas-1).IsPositive)
    (hg : ColumnForm (E := V ⊗[ℂ] W) A x (S.both π ρ) (S.mixed A π ρ s t)
      (TensorProduct.map H J) Φ F) (z : V ⊗[ℂ] W) :
    0 ≤ (⟪F (Φ (direct z)),Φ (direct z)⟫_ℂ).re :=
  ColumnForm.positive (E := V ⊗[ℂ] W) hg (fun G ↦
    incoming_sign (V := V) (W := W) (G := G) h hc k hl hr hs ht hb) z

end Sides
end Upq.Angular
