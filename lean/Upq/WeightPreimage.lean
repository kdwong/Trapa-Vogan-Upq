import Upq.HeadLayers
import Upq.HeadPair

/-! # Taking a preimage of prescribed weight -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {b : ℤ}

theorem Rational.weight_preimage {N : Space n} (hl : L.Rational) (f : L.V →ₗ[ℂ] N.V)
    (he : ∀ i v, N.E i i (f v) = f (L.E i i v))
    {γ : Weight n} {v : N.V} (hv : v ∈ N.weight γ) (hr : v ∈ LinearMap.range f) :
    ∃ y ∈ L.weight γ, f y = v := by
  obtain ⟨x,rfl⟩ := hr
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp (show x ∈ ker f ⊔ (ker f)ᗮ by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]
    exact Submodule.mem_top)
  rw [map_add,show f u = 0 from hu,zero_add] at hv ⊢
  refine ⟨w,?_,rfl⟩
  intro i
  have hk : L.E i i w - (γ i:ℂ) • w ∈ ker f := by
    rw [mem_ker,map_sub,map_smul,← he,hv,sub_self]
  have hs : L.E i i w ∈ (ker f)ᗮ := by
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro y hy
    rw [hl.hermitian]
    apply (Submodule.mem_orthogonal' _ _).mp hw
    rw [mem_ker,← he,show f y = 0 from hy,map_zero]
  have h := (ker f)ᗮ.sub_mem hs ((ker f)ᗮ.smul_mem (γ i:ℂ) hw)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp h _ hk))

namespace HeadFace
variable (F : HeadFace L M b) {δ γ : Weight n} (hl : L.Simple δ)
    (hm : M.Simple (frontWeight δ b))
include hl hm

theorem head_preimage {v : M.V} (hv : v ∈ M.weight (frontWeight γ b)) :
    ∃ y ∈ L.weight γ, F.f y = v := by
  have h₀ : M.E 0 0 v = ((b:ℂ)-(↑(0:ℕ):ℂ)) • v := by simpa using hv 0
  exact hl.rational.weight_preimage (N := M.tailSpace) F.f (fun i ↦ F.old i i)
    (fun i ↦ by simpa using hv i.succ) (F.layer_zero (F.in_layer hl hm h₀))

theorem first_preimage {v : M.V} (hv : v ∈ M.weight (frontWeight γ (b-1))) :
    ∃ y ∈ L.defining.weight γ, F.lower y = v := by
  have h₀ : M.E 0 0 v = ((b:ℂ)-(↑(1:ℕ):ℂ)) • v := by simpa using hv 0
  exact hl.rational.defining.weight_preimage (N := M.tailSpace) F.lower
    (fun i ↦ F.old_lower hm.rational i i)
    (fun i ↦ by simpa using hv i.succ) (F.layer_one (F.in_layer hl hm h₀))

theorem pair_surjective {v : M.Bundle} (hv : v ∈ M.defining.weight (frontWeight γ b)) :
    ∃ p ∈ L.defining.weight γ, ∃ q ∈ L.defining.weight γ, F.pair p q = v := by
  have hw := (M.defining_weight _ _).mp hv
  have h₀ := hw 0
  rw [show frontWeight γ b - box 0 = frontWeight γ (b-1) by
    funext i; induction i using Fin.cases <;> simp [box]] at h₀
  obtain ⟨p,hp,he⟩ := F.first_preimage hl hm h₀
  have hi (i : Fin n) : M.component i.succ v ∈ M.weight (frontWeight (γ-box i) b) := by
    rw [show frontWeight (γ-box i) b = frontWeight γ b - box i.succ by
      funext j; induction j using Fin.cases <;> simp [box,(Fin.succ_ne_zero i).symm]]
    exact hw i.succ
  choose y hy he' using fun i ↦ F.head_preimage hl hm (hi i)
  let q : L.Bundle := WithLp.toLp 2 y
  refine ⟨p,hp,q,(L.defining_weight _ _).mpr hy,?_⟩
  apply M.bundle_ext
  intro i
  induction i using Fin.cases with
  | zero => rw [F.pair_zero,he]
  | succ i => rw [F.pair_succ]; exact he' i

end HeadFace
end Upq.Angular.Space
