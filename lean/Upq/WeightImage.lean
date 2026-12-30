import Upq.DerivativeForm

/-! # The image of the Hermitian polynomial on a weight space -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {δ : Weight n} {A : Order n} {D : Rows}

theorem orthogonal_range {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {B : Module.End ℂ V} (hb : B.IsSymmetric) {x : V}
    (ho : ∀ v, B v = 0 → ⟪x,v⟫_ℂ = 0) : ∃ y, B y = x := by
  change x ∈ LinearMap.range B
  rw [← Submodule.orthogonal_orthogonal (LinearMap.range B),Submodule.mem_orthogonal']
  intro v hv
  apply ho
  apply ext_inner_right ℂ
  intro z
  rw [hb,inner_zero_left]
  exact (Submodule.mem_orthogonal' _ _).mp hv _ (LinearMap.mem_range_self _ z)

namespace Order

def restrictedP (A : Order n) (hl : L.Rational) (z : ℝ) :
    Module.End ℂ (L.defining.weight A.γ) :=
  (A.H L.defining * A.P L z).restrict
    (fun _ hx ↦ A.H_weight hl.defining (A.P_weight hl z hx))

theorem restrictedP_symm (ha : A.Presents D) (hl : L.Rational) (z : ℝ) :
    (A.restrictedP hl z).IsSymmetric :=
  fun x y ↦ polynomial_hermitian ha hl x.property y.property z

theorem PolyNonnegative.null {z : ℝ} (hp : A.PolyNonnegative L z)
    (ha : A.Presents D) (hl : L.Rational) {x : L.Bundle} (hx : x ∈ L.defining.weight A.γ)
    (hz : A.quadraticForm L z x = 0) : A.H L.defining (A.P L z x) = 0 := by
  have hh : (A.restrictedP hl z).IsPositive :=
    ⟨restrictedP_symm ha hl z,fun v ↦ hp _ v.property⟩
  exact congrArg Subtype.val (Hermitian.null hh (x := ⟨x,hx⟩) hz)

theorem preimage_of_orthogonal (ha : A.Presents D) (hl : L.Rational) {z : ℝ}
    {x : L.Bundle} (hx : x ∈ L.defining.weight A.γ)
    (ho : ∀ v ∈ L.defining.weight A.γ, A.H L.defining (A.P L z v) = 0 →
      ⟪A.H L.defining x,v⟫_ℂ = 0) :
    ∃ y ∈ L.defining.weight A.γ, A.H L.defining (A.P L z y) = A.H L.defining x := by
  obtain ⟨y,he⟩ := orthogonal_range (restrictedP_symm ha hl z)
    (x := ⟨_,A.H_weight hl.defining hx⟩) (fun v hv ↦ ho _ v.property (congrArg Subtype.val hv))
  exact ⟨y.val,y.property,congrArg Subtype.val he⟩

end Order
end Upq.Angular
