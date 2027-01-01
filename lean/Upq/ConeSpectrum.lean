import Upq.CompactSeparation
import ClassicalFPP.CompactGradingSpectrum

/-! # Scaling a functional on the joint eigenspaces of two operators -/

noncomputable section
open ClassicalFPP Finset Module
open scoped ComplexConjugate
namespace Upq.Angular.Cone
variable {d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

open DirectSum

private theorem scale_one (A : End ℂ V) (f : ℂ → V →ₗ[ℂ] ℂ) :
    ∃ g : V →ₗ[ℂ] ℂ, ∀ m : ℂ, ∀ v, A v = m • v → g v = f m v := by
  classical
  let U := A.eigenspace
  have hi : Function.Injective (coeLinearMap U) := A.eigenspaces_iSupIndep.dfinsupp_lsum_injective
  obtain ⟨r,hr⟩ := (coeLinearMap U).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let F := DirectSum.toModule ℂ ℂ ℂ (fun m ↦ (f m).comp (U m).subtype)
  refine ⟨F.comp r,?_⟩
  intro m v hv
  let w : U m := ⟨v,End.mem_eigenspace_iff.mpr hv⟩
  have he := LinearMap.congr_fun hr (lof ℂ ℂ (fun i ↦ ↥(U i)) m w)
  rw [LinearMap.comp_apply,coeLinearMap_lof,LinearMap.id_apply] at he
  change F (r w.val) = _
  rw [he]
  unfold F
  rw [DirectSum.toModule_lof]; rfl

theorem scale_two (A B : End ℂ V) (f : V →ₗ[ℂ] ℂ) (u : ℂ → ℂ → ℂ) :
    ∃ g : V →ₗ[ℂ] ℂ, ∀ m z : ℂ, ∀ v, A v = m • v → B v = z • v →
      g v = u m z * f v := by
  choose h hh using fun m ↦ scale_one B (fun z ↦ (u m z) • f)
  obtain ⟨g,hg⟩ := scale_one A h
  exact ⟨g,fun m z v ha hb ↦ (hg m v ha).trans (hh m z v hb)⟩

/-- The finite-dimensional Hermitian spectral theorem on a submodule. -/
structure Metric (V : Type) [AddCommGroup V] [Module ℂ V] where
  H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ
  symm : H.IsSymm
  pos : ∀ x, x ≠ 0 → 0 < (H x x).re

namespace Metric
variable (B : Metric V)

def restrict (S : Submodule ℂ V) : Metric S :=
  ⟨(B.H.comp S.subtype).compl₂ S.subtype,⟨fun x y ↦ B.symm.eq x y⟩,
    fun x hx ↦ B.pos x (fun h ↦ hx (Subtype.ext h))⟩

theorem represent [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] ℂ) :
    ∃ x : V, ∀ v, B.H x v = f v := by
  let : InnerProductSpace.Core ℂ V := positiveHermitianCore B.H B.symm B.pos
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore inferInstance
  exact ⟨(InnerProductSpace.toDual ℂ V).symm (LinearMap.toContinuousLinearMap f),
    fun v ↦ InnerProductSpace.toDual_symm_apply (x := v) (y := LinearMap.toContinuousLinearMap f)⟩

theorem vanishes {x : V} (h : ∀ y, B.H x y = 0) : x = 0 := by
  by_contra hn
  have := B.pos x hn
  rw [h x,Complex.zero_re] at this
  exact lt_irrefl _ this

theorem span (S : Submodule ℂ V) [FiniteDimensional ℂ S] (A : End ℂ V)
    (ha : ∀ x ∈ S, A x ∈ S) (hh : ∀ x y, B.H (A x) y = B.H x (A y))
    (T : Submodule ℂ V) (he : ∀ (m : ℂ) (v : V), v ∈ S → A v = m • v → v ∈ T) : S ≤ T := by
  let E := A.restrict ha
  let R := B.restrict S
  have hr := hermitian_eigenspaces_eq_top R.H R.symm R.pos E (fun x y ↦ hh x y)
  have h : ⊤ ≤ T.comap S.subtype := by
    rw [← hr]
    refine iSup_le fun m x hx ↦ he m x x.property ?_
    exact congrArg Subtype.val (End.mem_eigenspace_iff.mp hx)
  exact fun x hx ↦ h (show (⟨x,hx⟩ : S) ∈ (⊤ : Submodule ℂ S) from trivial)

end Metric
end Upq.Angular.Cone
end
