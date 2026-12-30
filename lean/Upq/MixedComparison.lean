import Upq.MixedMetric
import Upq.WeightCover

/-! # A sufficient comparison on the image of the dual polynomial -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order
variable {w y : L.paired.V} {a : ℤ}
variable (ha : A.Presents D) (hl : L.Rational)

include ha hl

theorem mixed_null (hw : w ∈ L.paired.weight A.γ) (z t : ℝ)
    (he : A.H L.paired (A.QQ L t w) = 0) : A.H L.paired (A.mixedAction L z t w) = 0 := by
  rw [mixed_left ha hl hw]
  apply polynomial_radical ha hl.contragredient (coupling_weight (QQ_weight hl hw t) _)
  rw [coupling_H hl A,he,map_zero]

theorem mixed_comparison (hp : Opposition.polynomial (dual D) a) (z : ℝ)
    (J : Module.End ℂ L.paired.V)
    (hj : ∀ x, A.Generated L.paired x → J x = 0 → A.H L.paired x = 0)
    (hk : ∀ s : ℝ, 0 < s → ∀ x, A.Generated L.paired x →
      J (A.P L.contragredient z (coupling L (n+(a:ℝ)+z-1) (A.QQ L a x)) +
        (s:ℂ) • A.QQ L a x) = 0 → J (A.QQ L a x) = 0) :
    A.mixedSign L z a := by
  let H := A.H L.paired ∘ₗ A.QQ L a
  let T := A.pairedAction L z a
  refine Hermitian.weight_cover (H := H) (P := T) (W := L.paired.weight A.γ)
    (fun _ hx ↦ A.H_weight hl.contragredient.defining (QQ_weight hl hx a))
    (fun _ hx ↦ paired_weight hl hx z a)
    (fun _ hx _ hy ↦ QQ_hermitian hl hx ha hy a)
    (fun _ hx ↦ QQ_sign hl hx ha hp)
    (fun _ hx _ hy ↦ mixed_hermitian ha hl hx hy z a)
    (fun _ hx ↦ mixed_null ha hl hx z a)
    (S := A.generated L.paired) generated_le ?_ ?_ (J ∘ₗ A.QQ L a) ?_ ?_
  · intro v hv
    exact Generated.couple hl (.auxiliary hl.contragredient z hv) _
  · intro v hv
    obtain ⟨u,hu,he⟩ := generated_image ha hl.contragredient.defining hv
    refine ⟨u,hu,?_⟩
    have hd := QQ_radical hl ((L.paired.weight A.γ).sub_mem hu.weight hv) ha
      (by rw [map_sub,he,sub_self]) a
    rw [map_sub,map_sub,sub_eq_zero] at hd
    exact hd
  · exact fun x hx ↦ hj _ (Generated.QQ hl hx _)
  · intro s hs x hx he
    apply hk s hs x hx
    rw [comp_apply,map_add,map_smul] at he
    rw [← mixed_left ha hl (generated_le hx)]
    exact he

end Order
end Upq.Angular
