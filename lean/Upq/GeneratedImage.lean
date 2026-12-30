import Upq.Generated
import Upq.WeightForm

/-! # Generation modulo the radical without any sign assumption -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {n : ℕ} {A : Order n} {D : Rows} {L M : Space n}

variable (ha : A.Presents D) (hl : L.Rational)
include ha hl

theorem generated_image {x : L.V} (hx : x ∈ L.weight A.γ) :
    ∃ y, A.Generated L y ∧ A.H L y = A.H L x := by
  change A.H L x ∈ (A.generated L).map (A.H L)
  rw [← Submodule.orthogonal_orthogonal ((A.generated L).map (A.H L)),Submodule.mem_orthogonal']
  intro z hz
  let W := L.weight A.γ
  let p := adjoint W.subtype z
  have hp : p.val ∈ L.weight A.γ := p.property
  have he : A.H L p.val = 0 := by
    apply (annihilator ha).radical ha hl hp
    intro y hy
    rw [hermitian ha hl hp hy.weight,← inner_conj_symm]
    have hg : ⟪A.H L y,p.val⟫_ℂ = ⟪A.H L y,z⟫_ℂ :=
      Hermitian.projection_inner (A.H_weight hl hy.weight) z
    rw [hg,(Submodule.mem_orthogonal _ _).mp hz _ ⟨y,hy,rfl⟩,map_zero]
  have hg : ⟪A.H L x,p.val⟫_ℂ = ⟪A.H L x,z⟫_ℂ :=
    Hermitian.projection_inner (A.H_weight hl hx) z
  rw [← hg,hermitian ha hl hx hp,he,inner_zero_right]

theorem nonnegative_of_generated
    (h : ∀ y, A.Generated L y → 0 ≤ (⟪A.H L y,y⟫_ℂ).re) : A.Nonnegative L := by
  intro x hx
  obtain ⟨y,hy,he⟩ := generated_image ha hl hx
  rw [← he,hermitian ha hl hy.weight hx,← he,← hermitian ha hl hy.weight hy.weight]
  exact h y hy

theorem poly_of_generated {z : ℝ}
    (h : ∀ y, A.Generated L.defining y → 0 ≤ (⟪A.H L.defining (A.P L z y),y⟫_ℂ).re) :
    A.PolyNonnegative L z := by
  intro x hx
  obtain ⟨y,hy,he⟩ := generated_image ha hl.defining hx
  have hp := polynomial_radical ha hl (Submodule.sub_mem _ hy.weight hx)
    (by rw [map_sub,he,sub_self]) z
  rw [map_sub,map_sub,sub_eq_zero] at hp
  rw [← hp,polynomial_hermitian ha hl hy.weight hx,← hp,← polynomial_hermitian ha hl hy.weight hy.weight]
  exact h y hy

end Upq.Angular.Order
