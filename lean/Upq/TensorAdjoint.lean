import Upq.Tensors

/-! # The adjoint identities (3) -/

noncomputable section
open Finset
namespace Upq

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Closure under adjoints can be checked on the algebra generators. -/
theorem adjoints_adjoin (H : Sesqui V) (S : Set (Module.End ℂ V))
    (hS : ∀ a ∈ S, ∃ a' ∈ Algebra.adjoin ℂ S, ∀ x y, H (a x) y = H x (a' y)) :
    HasAdjoints H (Algebra.adjoin ℂ S) := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact hS a ha
  | algebraMap c =>
    refine ⟨algebraMap ℂ _ (star c), (Algebra.adjoin ℂ S).algebraMap_mem _, ?_⟩
    intro x y
    simp [Module.algebraMap_end_apply]
  | add a b _ _ h₁ h₂ =>
    obtain ⟨a',ha',ha⟩ := h₁
    obtain ⟨b',hb',hb⟩ := h₂
    refine ⟨a'+b', (Algebra.adjoin ℂ S).add_mem ha' hb', fun x y ↦ ?_⟩
    simp [ha,hb]
  | mul a b _ _ h₁ h₂ =>
    obtain ⟨a',ha',ha⟩ := h₁
    obtain ⟨b',hb',hb⟩ := h₂
    refine ⟨b'*a', (Algebra.adjoin ℂ S).mul_mem hb' ha', fun x y ↦ ?_⟩
    rw [Module.End.mul_apply, ha, hb, Module.End.mul_apply]

namespace TensorPair
variable {ι : Type*} [Fintype ι] (E : ι → ι → Module.End ℂ V) (J : ι → ℂ)
    (H : Sesqui V)

def traceForm (ι : Type*) [Fintype ι] (H : Sesqui V) : Sesqui (Space ι V) :=
  (H.diagonal ι).diagonal ι

theorem trace_symm (h : H.IsSymm) : (traceForm ι H).IsSymm :=
  Sesqui.diagonal_symm _ (H.diagonal_symm h)

/-- The matrix-unit identity Eᵢⱼ♯ = Jᵢᵢ Jⱼⱼ Eⱼᵢ. -/
def UnitAdjoint : Prop :=
  ∀ i j x y, H (E i j x) y = H x ((J i * J j) • E j i y)

theorem left_adjoint (h : UnitAdjoint E J H) (x y : Space ι V) :
    traceForm ι H (left E x) y = traceForm ι H x (signLeft J (left E (signLeft J y))) := by
  unfold UnitAdjoint at h
  simp only [traceForm, Sesqui.diagonal_apply, left_apply, signLeft_apply,
    map_sum, LinearMap.sum_apply, smul_sum, map_smul, h]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  exact sum_congr rfl fun k _ ↦ sum_congr rfl fun i _ ↦ by rw [mul_comm, mul_smul]

theorem right_adjoint (h : UnitAdjoint E J H) (x y : Space ι V) :
    traceForm ι H (right E x) y = traceForm ι H x (signRight J (right E (signRight J y))) := by
  unfold UnitAdjoint at h
  simp only [traceForm, Sesqui.diagonal_apply, right_apply, signRight_apply,
    map_sum, LinearMap.sum_apply, smul_sum, map_smul, h]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [mul_smul]

theorem signLeft_adjoint (hJ : ∀ i, star (J i) = J i) (x y : Space ι V) :
    traceForm ι H (signLeft J x) y = traceForm ι H x (signLeft J y) := by
  simp only [traceForm, Sesqui.diagonal_apply, signLeft_apply, map_smulₛₗ,
    starRingEnd_apply, LinearMap.smul_apply, RingHom.id_apply, hJ]

theorem signRight_adjoint (hJ : ∀ i, star (J i) = J i) (x y : Space ι V) :
    traceForm ι H (signRight J x) y = traceForm ι H x (signRight J y) := by
  simp only [traceForm, Sesqui.diagonal_apply, signRight_apply, map_smulₛₗ,
    starRingEnd_apply, LinearMap.smul_apply, RingHom.id_apply, hJ]

def firstAlgebra : Subalgebra ℂ (Module.End ℂ (Space ι V)) :=
  Algebra.adjoin ℂ {signLeft J, left E}

def secondAlgebra : Subalgebra ℂ (Module.End ℂ (Space ι V)) :=
  Algebra.adjoin ℂ {signRight J, right E}

theorem first_adjoint (h : UnitAdjoint E J H) (hJ : ∀ i, star (J i) = J i) :
    HasAdjoints (traceForm ι H) (firstAlgebra E J) := by
  apply adjoints_adjoin
  have h₁ : signLeft J ∈ firstAlgebra E J := Algebra.subset_adjoin (by simp)
  have h₂ : left E ∈ firstAlgebra E J := Algebra.subset_adjoin (by simp)
  rintro a (rfl | ha)
  · exact ⟨_, h₁, signLeft_adjoint J H hJ⟩
  · rw [Set.mem_singleton_iff] at ha
    subst a
    exact ⟨_, (firstAlgebra E J).mul_mem ((firstAlgebra E J).mul_mem h₁ h₂) h₁,
      left_adjoint E J H h⟩

theorem second_adjoint (h : UnitAdjoint E J H) (hJ : ∀ i, star (J i) = J i) :
    HasAdjoints (traceForm ι H) (secondAlgebra E J) := by
  apply adjoints_adjoin
  have h₁ : signRight J ∈ secondAlgebra E J := Algebra.subset_adjoin (by simp)
  have h₂ : right E ∈ secondAlgebra E J := Algebra.subset_adjoin (by simp)
  rintro a (rfl | ha)
  · exact ⟨_, h₁, signRight_adjoint J H hJ⟩
  · rw [Set.mem_singleton_iff] at ha
    subst a
    exact ⟨_, (secondAlgebra E J).mul_mem ((secondAlgebra E J).mul_mem h₁ h₂) h₁,
      right_adjoint E J H h⟩

end TensorPair
end Upq
