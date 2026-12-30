import Upq.HermitianProduct

/-! # Compression to a subspace containing the image -/

noncomputable section
namespace Upq.Hermitian
open LinearMap
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {A J : Module.End ℂ V} {M : Submodule ℂ V}

def compress (M : Submodule ℂ V) (A : Module.End ℂ V) : Module.End ℂ M :=
  (adjoint M.subtype) ∘ₗ A ∘ₗ M.subtype

theorem compress_form (M : Submodule ℂ V) (A : Module.End ℂ V) (x y : M) :
    ⟪compress M A x,y⟫_ℂ = ⟪A x.val,y.val⟫_ℂ :=
  adjoint_inner_left M.subtype y (A x.val)

theorem compress_symm (M : Submodule ℂ V) (h : A.IsSymmetric) :
    (compress M A).IsSymmetric := by
  intro x y
  rw [compress_form,h,compress,comp_apply,adjoint_inner_right]
  rfl

theorem compress_nonnegative (M : Submodule ℂ V) (h : A.IsSymmetric) :
    (compress M A).IsPositive ↔ ∀ x ∈ M, 0 ≤ (⟪A x,x⟫_ℂ).re := by
  refine ⟨?_,fun hp ↦ ⟨compress_symm M h,?_⟩⟩
  · intro hp x hx
    have he := hp.2 ⟨x,hx⟩
    rw [compress_form] at he
    exact he
  · intro x
    rw [compress_form]
    exact hp _ x.property

theorem projection_inner {x : V} (hx : x ∈ M) (y : V) :
    ⟪x,M.subtype (adjoint M.subtype y)⟫_ℂ = ⟪x,y⟫_ℂ :=
  adjoint_inner_right M.subtype ⟨x,hx⟩ y

theorem projected (hs : J.IsSymmetric) (hr : J.range ≤ M) (x : V) :
    J (M.subtype (adjoint M.subtype x)) = J x := by
  apply ext_inner_right ℂ
  intro y
  rw [hs,hs,← inner_conj_symm,projection_inner (hr (mem_range_self J y)),inner_conj_symm]

theorem positive_compress (hs : J.IsSymmetric) (hr : J.range ≤ M) :
    (compress M J).IsPositive ↔ J.IsPositive := by
  rw [compress_nonnegative M hs]
  refine ⟨fun hp ↦ ⟨hs,?_⟩,fun hp x _ ↦ hp.2 x⟩
  intro x
  have hx := hp (M.subtype (adjoint M.subtype x)) (adjoint M.subtype x).property
  rw [projected hs hr,projection_inner (hr (mem_range_self J x))] at hx
  exact hx

end Upq.Hermitian
