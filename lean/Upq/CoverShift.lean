import Upq.JointSolve

/-! # Injectivity of a translated operator on a finite-dimensional image -/

noncomputable section
open LinearMap
namespace Upq.Hermitian
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem shifted_image {U : Submodule ℂ V} {P J B : Module.End ℂ V} {a : ℂ} (ha : a ≠ 0)
    (hp : ∀ x ∈ U, P x ∈ U) (he : ∀ x ∈ U, J (P x) = B (J x))
    (hc : ∀ x ∈ U, ∃ y ∈ U, J (P (P y + a • y - x)) = 0) :
    ∀ x ∈ U, J (P x + a • x) = 0 → J x = 0 := by
  let W := U.map J
  let T := B + a • (1 : Module.End ℂ V)
  have ht (x : V) (hx : x ∈ U) : T (J x) = J (P x + a • x) := by
    rw [map_add,map_smul,he x hx]
    rfl
  have hs : ∀ y ∈ W, T y ∈ W := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,U.add_mem (hp x hx) (U.smul_mem _ hx),(ht x hx).symm⟩
  have hsur : Function.Surjective (T.restrict hs) := by
    rintro ⟨_,x,hx,rfl⟩
    obtain ⟨y,hy,hz⟩ := hc x hx
    let u := a⁻¹ • (x-P y)
    have hu : u ∈ U := U.smul_mem _ (U.sub_mem hx (hp _ hy))
    refine ⟨⟨J u,u,hu,rfl⟩,Subtype.ext ?_⟩
    change T (J u) = J x
    have hd : P u + a • u = x - a⁻¹ • P (P y + a • y - x) := by
      unfold u
      rw [smul_inv_smul₀ ha,map_smul,map_sub,map_sub,map_add,map_smul,smul_sub,smul_sub,smul_add,
        inv_smul_smul₀ ha]
      abel
    rw [ht u hu,hd,map_sub,map_smul,hz,smul_zero,sub_zero]
  intro x hx hz
  have hi := LinearMap.injective_iff_surjective.mpr hsur
  have hh : T.restrict hs ⟨J x,x,hx,rfl⟩ = T.restrict hs 0 := by
    rw [map_zero]
    exact Subtype.ext ((ht x hx).trans hz)
  exact congrArg Subtype.val (hi hh)

end Upq.Hermitian
