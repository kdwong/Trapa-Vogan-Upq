import Upq.DualMetric
import Upq.PositiveCover

/-! # A criterion for the sign of the polynomial on the dual defining factor -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}
namespace Order

def DualCover (A : Order n) (L : Space n) (z : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ w ∈ L.contragredient.weight A.γ, ∃ y ∈ L.contragredient.weight A.γ,
    A.H L.contragredient (A.Q L z y + (s:ℂ) • y - w) = 0

theorem DualCover.sign (ha : A.Presents D) (hl : L.Rational) (hp : Opposition.positive D)
    (h : A.DualCover L z) {w : L.Bundle} (hw : w ∈ L.contragredient.weight A.γ) :
    0 ≤ (⟪A.H L.contragredient (A.Q L z w),w⟫_ℂ).re := by
  let H := A.restricted hl.contragredient
  let R : Module.End ℂ (L.contragredient.weight A.γ) :=
    (A.Q L z).restrict (fun _ hy ↦ A.Q_weight hl hy z)
  have hm : H.IsPositive := (hp _ ha _ hl.contragredient).psd ha hl.contragredient
  have he : (H * R).IsSymmetric := fun p q ↦ Q_hermitian ha hl p.property q.property _
  have hk : ker H ≤ ker (H * R) := by
    intro v hv
    apply mem_ker.mpr
    apply Subtype.ext
    exact Q_radical ha hl v.property (congrArg Subtype.val (mem_ker.mp hv)) z
  have hc : (H * R).IsPositive := by
    apply Hermitian.positive_of_cover hm he hk
    intro s hs p
    obtain ⟨y,hy,heq⟩ := h s hs _ p.property
    refine ⟨⟨y,hy⟩,Subtype.ext ?_⟩
    rw [map_sub,map_add,map_smul,sub_eq_zero] at heq
    exact heq
  exact hc.2 ⟨w,hw⟩

end Order
end Upq.Angular
