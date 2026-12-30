import Upq.LinkSymmetry

/-! # The radical of the form on the symmetric weight space -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Order

theorem fused_null (ha : A.Presents D) (hl : L.Rational) (hp : Opposition.positive D)
    (hb : Opposition.polynomial D b)
    {w : (L.power d).V} (hw : w ∈ L.symWeight d A.γ)
    (he : (⟪A.H (L.power d) (A.fused L b 1 d w),w⟫_ℂ).re = 0) :
    A.H (L.power d) (A.fused L b 1 d w) = 0 := by
  let P : Module.End ℂ (L.symWeight d A.γ) :=
    (A.H (L.power d) * A.fused L b 1 d).restrict
      (fun _ hx ↦ sym_H hl (positive_fused_mem hl ha hp hb hx))
  have hh : P.IsPositive := by
    refine ⟨fun x y ↦ ?_,fun x ↦ ?_⟩
    · exact fused_hermitian ha hl hp hb (Or.inl rfl) x.property.1 y.property.1
        x.property.2 y.property.2
    · exact lemma74 ha hl hp hb (Or.inl rfl) x.property.1 x.property.2
  exact congrArg Subtype.val (Hermitian.null hh (x := ⟨w,hw⟩) he)

end Order
end Upq.Angular
