import Upq.CyclicImage

/-! # An invariant subspace annihilated by the second column -/

noncomputable section
open LinearMap
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V U : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup U] [Module ℂ U]

/-- There is no eigenvector of the transpose of $P$ fixed by the transpose of $K$. -/
def NoJointCovector (K P : Module.End ℂ V) : Prop :=
  ∀ f : V →ₗ[ℂ] ℂ, (∀ x, f (K x) = f x) → ∀ c : ℂ, (∀ x, f (P x) = c * f x) → f = 0

variable {H K P : Module.End ℂ V} {d : U →ₗ[ℂ] V}

theorem adjoint_compatible (hh : H.IsSymmetric) (hp : (H*P).IsSymmetric) (x : V) :
    adjoint P (H x) = H (P x) := by
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left,hh]
  exact (hp x y).symm

theorem NoJointCovector.zero (h : NoJointCovector K P)
    {x : V} (hk : adjoint K x = x) {c : ℂ} (hp : adjoint P x = c • x) :
    x = 0 := by
  have hz : innerₛₗ ℂ x = 0 := by
    apply h _ _ (conj c)
    · intro y
      change ⟪x,P y⟫_ℂ = _ * ⟪x,y⟫_ℂ
      rw [← adjoint_inner_left,hp,inner_smul_left]
    · intro y
      change ⟪x,K y⟫_ℂ = ⟪x,y⟫_ℂ
      rw [← adjoint_inner_left,hk]
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp (LinearMap.congr_fun hz x)

theorem NoJointCovector.vanish (h : NoJointCovector K P)
    (N : Submodule ℂ V) (hk : ∀ x ∈ N, adjoint K x = x) (hp : ∀ x ∈ N, adjoint P x ∈ N) :
    ∀ x ∈ N, x = 0 := by
  intro x hx
  by_contra hn
  have : Nontrivial N := ⟨⟨⟨x,hx⟩,0,fun he ↦ hn (congrArg Subtype.val he)⟩⟩
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue ((adjoint P).restrict hp)
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  exact hv.2 (Subtype.ext (h.zero (hk _ v.property) (c := c)
    (congrArg Subtype.val hv.apply_eq_smul)))

theorem NoJointCovector.image (h : NoJointCovector K P)
    (hh : H.IsSymmetric) (hk : (H*K).IsSymmetric) (hp : (H*P).IsSymmetric)
    (hd : ∀ x, K (d x) = d x) (S : Submodule ℂ U)
    (hs : ∀ x ∈ S, ∃ y ∈ S, H (P (d x)) = H (d y)) :
    ∀ x ∈ S, H (d x) = 0 := by
  let N := S.map (H ∘ₗ d)
  have hf : ∀ z ∈ N, adjoint K z = z := by
    rintro _ ⟨x,_,rfl⟩
    rw [comp_apply,adjoint_compatible hh hk,hd]
  have hg : ∀ z ∈ N, adjoint P z ∈ N := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := hs x hx
    rw [comp_apply,adjoint_compatible hh hp,he]
    exact ⟨y,hy,rfl⟩
  exact fun x hx ↦ h.vanish N hf hg _ ⟨x,hx,rfl⟩

end Upq.Hermitian
