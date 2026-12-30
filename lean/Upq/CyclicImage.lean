import Upq.GramQuotient
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Generation from the image of a self-adjoint map -/

noncomputable section
open LinearMap Set
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

def Generates (W : Submodule ℂ V) (K P : Module.End ℂ V) : Prop :=
  ∀ S : Submodule ℂ V, S ≤ W → (∀ v ∈ W, K v ∈ S) → (∀ v ∈ S, P v ∈ S) → W ≤ S

theorem generates {W : Submodule ℂ V} {K P T : Module.End ℂ V}
    (hs : K.IsSymmetric) (ha : ∀ x y, ⟪P x,y⟫_ℂ = ⟪x,T y⟫_ℂ)
    (hk : ∀ v ∈ W, K v ∈ W) (ht : ∀ v ∈ W, T v ∈ W)
    (he : ∀ v ∈ W, K v = 0 → ∀ μ : ℂ, T v = μ • v → v = 0) :
    Generates W K P := by
  intro S hsw hks hps
  let N := W ⊓ Sᗮ
  have hN (v) (hv : v ∈ N) : T v ∈ N := by
    refine ⟨ht v hv.1,(Submodule.mem_orthogonal _ _).mpr ?_⟩
    intro u hu
    rw [← ha]
    exact (Submodule.mem_orthogonal _ _).mp hv.2 _ (hps u hu)
  have h₀ : N = ⊥ := by
    by_contra hn
    have : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hn
    obtain ⟨μ,hμ⟩ := Module.End.exists_eigenvalue (T.restrict hN)
    obtain ⟨v,hv⟩ := hμ.exists_hasEigenvector
    have h : K v.val = 0 := by
      apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
      rw [hs]
      exact (Submodule.mem_orthogonal' _ _).mp v.property.2 _ (hks _ (hk _ v.property.1))
    exact hv.2 (Subtype.ext (he v.val v.property.1 h μ (congrArg Subtype.val hv.apply_eq_smul)))
  intro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (show x ∈ S ⊔ Sᗮ by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]
    exact Submodule.mem_top)
  have hm : v ∈ N := ⟨by simpa using W.sub_mem hx (hsw hu),hv⟩
  rw [h₀,Submodule.mem_bot] at hm
  rwa [hm,add_zero]

end Upq.Hermitian
