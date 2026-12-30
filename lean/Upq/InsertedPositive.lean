import Upq.SymmetricForm
import Upq.PositiveImages
import Upq.EndpointExterior
import Upq.CompactKAction

/-! # Nonnegativity on the image of the iterated lowering map -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}
namespace Order
open Space

theorem inserted_positive {D : Rows} (ha : A.Presents D) {x : Row}
    (ha' : (A.prepend x 0).Presents (x ::ₘ D))
    (hb : ∀ i, A.γ i ≤ x.γ) (hu : ∀ y ∈ D, y.u ≤ x.u)
    (hl : L.Rational) (hm : M.Rational) (F : L.HeadMap M b) (hf : b = x.γ+d)
    (hp : Opposition.positive D) (hq : Opposition.polynomial D (x.v+1))
    {v : (L.power d).V} (hv : v ∈ L.symWeight d A.γ) :
    0 ≤ (⟪(A.prepend x 0).H M (F.layer.φ hm d v),F.layer.φ hm d v⟫_ℂ).re := by
  have ht : Opposition.polynomial D (x.u+1) := Opposition.beyond_upper (a := x.u+1) hp
    (fun y hy ↦ (hu y hy).trans (Int.le_add_one le_rfl))
  have hu' (i) : A.upperEnd i ≤ x.u := hu _ (ha.1 ▸ A.mem_rows i)
  let f := F.layer.φ hm d ∘ₗ (L.symWeight d A.γ).subtype
  have hw (y : L.symWeight d A.γ) : f y ∈ M.weight (A.prepend x 0).γ := by
    rw [prepend_γ,show x.γ = b-d by omega]
    exact F.layer.φ_weight hm y.property.1
  have ho (y : L.symWeight d A.γ) : f y ∈ M.tailSpace.weight A.γ := by
    intro i
    have h := hw y i.succ
    rw [prepend_γ,front_old] at h
    exact h
  refine Hermitian.positive_images (symmetric_pos ha hl hp ht d) (symmetric_pos ha hl hp hq d)
    f (U := A.H M.tailSpace) (J := (A.prepend x 0).H M)
    (fun y z ↦ hermitian ha hm.tailSpace (ho y) (ho z))
    (fun y ↦ hp A ha _ hm.tailSpace _ (ho y))
    (fun y z ↦ hermitian ha' hm (hw y) (hw z)) ?_ ?_ ⟨v,hv⟩
  · intro y hy
    change A.H M.tailSpace (F.layer.φ hm d y.val) = 0
    rw [opposition_map (hl.power d) hm.tailSpace _ (F.layer.φ_old hm d),
      symmetric_radical ha hl hp hu' ht y hy,map_zero]
  · intro y
    obtain ⟨z,hz,h₁,h₂⟩ := inserted_form ha hb hu' hl hm F hf y.property
    refine ⟨⟨z,hz⟩,?_,h₂.symm⟩
    exact congrArg (adjoint (L.symWeight d A.γ).subtype) (congrArg (A.H (L.power d)) h₁)

end Order
end Upq.Angular
