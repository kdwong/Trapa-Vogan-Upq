import Upq.SpectralMap

/-! # Intertwining a function of a Hermitian operator -/

noncomputable section
open LinearMap
namespace Upq.Hermitian
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {A : Module.End ℂ V} {B : Module.End ℂ W}

theorem spectral_map (ha : A.IsSymmetric) (hb : B.IsSymmetric) (f : ℝ → ℝ)
    (T : V →ₗ[ℂ] W) (ht : ∀ x, B (T x) = T (A x)) (x : V) :
    spectral hb f (T x) = T (spectral ha f x) := by
  let e := ha.eigenvectorBasis rfl
  have hn (i) : A (e i) = ((ha.eigenvalues rfl i) : ℂ) • e i :=
    ha.apply_eigenvectorBasis rfl i
  have hn' (i) : B (T (e i)) = ((ha.eigenvalues rfl i) : ℂ) • T (e i) := by
    rw [ht,hn,map_smul]
  rw [← e.sum_repr x,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,map_smul,spectral_eigen hb f (hn' i),spectral_eigen ha f (hn i),
    map_smul,map_smul]

theorem spectral_subspace (ha : A.IsSymmetric) (f : ℝ → ℝ) {S : Submodule ℂ V}
    (hs : ∀ x ∈ S, A x ∈ S) {x : V} (hx : x ∈ S) :
    spectral ha f x ∈ S := by
  have he := spectral_map (ha.restrict_invariant hs) ha f S.subtype (fun _ ↦ rfl) ⟨x,hx⟩
  exact he.symm ▸ (spectral (ha.restrict_invariant hs) f ⟨x,hx⟩).property

theorem spectral_on (ha : A.IsSymmetric) (hb : B.IsSymmetric) (f : ℝ → ℝ)
    {S : Submodule ℂ V} (hs : ∀ x ∈ S, A x ∈ S)
    (T : V →ₗ[ℂ] W) (ht : ∀ x ∈ S, B (T x) = T (A x)) {x : V} (hx : x ∈ S) :
    spectral hb f (T x) = T (spectral ha f x) := by
  have he := spectral_map (ha.restrict_invariant hs) ha f S.subtype (fun _ ↦ rfl) ⟨x,hx⟩
  have he' := spectral_map (ha.restrict_invariant hs) hb f (T ∘ₗ S.subtype)
    (fun u ↦ ht u.val u.property) ⟨x,hx⟩
  exact he'.trans (congrArg T he.symm)

end Upq.Hermitian
