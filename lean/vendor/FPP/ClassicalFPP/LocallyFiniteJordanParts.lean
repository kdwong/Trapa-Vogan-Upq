import SharedGK.Modules.Basic
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

open Module
open scoped DirectSum

namespace ClassicalFPP

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem map_maxGenEigenspace_of_intertwining
    {f : End ℂ V} {g : End ℂ W} (t : V →ₗ[ℂ] W) (ht : ∀ v, t (f v) = g (t v))
    (a : ℂ) {v : V} (hv : v ∈ f.maxGenEigenspace a) : t v ∈ g.maxGenEigenspace a := by
  have step (v : V) : t ((f - a • 1) v) = (g - a • 1) (t v) := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      map_sub, map_smul, ht]
  have power (n : ℕ) : ∀ v : V, t (((f - a • 1) ^ n) v) = ((g - a • 1) ^ n) (t v) := by
    induction n with
    | zero => simp
    | succ n ih =>
        intro v
        rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, step]
  obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hv
  exact (Module.End.mem_maxGenEigenspace _ _ _).mpr
    ⟨n, (power n v).symm.trans (by rw [hn, map_zero])⟩

/-- The generalized eigenspaces span the space when every vector is
contained in a finite-dimensional invariant subspace. -/
theorem iSup_maxGenEigenspace_eq_top_of_locallyFinite (f : End ℂ V)
    (h : ∀ v, ∃ S : Submodule ℂ V, Module.Finite ℂ S ∧ v ∈ S ∧
      ∀ x ∈ S, f x ∈ S) :
    (⨆ a : ℂ, f.maxGenEigenspace a) = ⊤ := by
  apply top_unique
  intro v _
  obtain ⟨S, hS, hv, hstable⟩ := h v
  letI := hS
  let g : End ℂ S := f.restrict hstable
  have hs : (⨆ a : ℂ, g.maxGenEigenspace a) ≤
      (⨆ a : ℂ, f.maxGenEigenspace a).comap S.subtype := by
    refine iSup_le fun a y hy ↦ ?_
    exact Submodule.mem_iSup_of_mem a
      (map_maxGenEigenspace_of_intertwining (f := g) (g := f) S.subtype (fun _ ↦ rfl) a hy)
  rw [Module.End.iSup_maxGenEigenspace_eq_top g] at hs
  exact hs (show (⟨v, hv⟩ : S) ∈ ⊤ from Submodule.mem_top)

section

variable (f : End ℂ V) (hf : (⨆ a : ℂ, f.maxGenEigenspace a) = ⊤)

local notation "F" => fun a : ℂ ↦ f.maxGenEigenspace a

private def genEigenspaceDecomposition : DirectSum.Decomposition (F) := by
  classical
  exact (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    f.independent_maxGenEigenspace hf).chooseDecomposition

/-- The endomorphism acting on every generalized eigenspace by its
eigenvalue. -/
def locallyFiniteSemisimplePart : End ℂ V := by
  classical
  letI := genEigenspaceDecomposition f hf
  exact (DirectSum.toModule ℂ ℂ V (fun a ↦ a • (F a).subtype)).comp
    (DirectSum.decomposeLinearEquiv (F)).toLinearMap

theorem locallyFiniteSemisimplePart_apply_of_mem (a : ℂ) {v : V}
    (hv : v ∈ F a) : locallyFiniteSemisimplePart f hf v = a • v := by
  classical
  letI := genEigenspaceDecomposition f hf
  let w : F a := ⟨v, hv⟩
  change (DirectSum.toModule ℂ ℂ V (fun a ↦ a • (F a).subtype))
    (DirectSum.decomposeLinearEquiv (F) (w : V)) = a • v
  rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_coe]
  change (DirectSum.toModule ℂ ℂ V (fun a ↦ a • (F a).subtype))
    (DirectSum.lof ℂ ℂ (F) a w) = a • v
  simp only [DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.subtype_apply] <;> rfl

/-- The difference between the original action and its scalar action
on the generalized eigenspaces. -/
def locallyFiniteNilpotentPart : End ℂ V :=
  f - locallyFiniteSemisimplePart f hf

theorem locallyFiniteNilpotentPart_apply_of_mem (a : ℂ) {v : V}
    (hv : v ∈ F a) : locallyFiniteNilpotentPart f hf v = f v - a • v := by
  rw [locallyFiniteNilpotentPart, LinearMap.sub_apply,
    locallyFiniteSemisimplePart_apply_of_mem f hf a hv]

theorem locallyFiniteNilpotentPart_eq_zero_of_eigenspaces
    (h : (⨆ a : ℂ, f.eigenspace a) = ⊤) : locallyFiniteNilpotentPart f hf = 0 := by
  ext v
  have hv : v ∈ ⨆ a : ℂ, f.eigenspace a := h.symm ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem a v hv =>
      rw [locallyFiniteNilpotentPart_apply_of_mem f hf a
          ((Module.End.eigenspace_le_maxGenEigenspace (f := f) (μ := a)) hv),
        Module.End.mem_eigenspace_iff.mp hv, sub_self, LinearMap.zero_apply]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy, LinearMap.zero_apply, add_zero]

theorem iSup_eigenspaces_eq_top_of_nilpotentPart_eq_zero
    (h : locallyFiniteNilpotentPart f hf = 0) : (⨆ a : ℂ, f.eigenspace a) = ⊤ := by
  rw [← hf]
  apply le_antisymm
  · exact iSup_mono fun a ↦ Module.End.eigenspace_le_maxGenEigenspace (f := f) (μ := a)
  · apply iSup_le
    intro a v hv
    apply (le_iSup (fun a ↦ f.eigenspace a) a)
    apply Module.End.mem_eigenspace_iff.mpr
    apply sub_eq_zero.mp
    rw [← locallyFiniteNilpotentPart_apply_of_mem f hf a hv, h, LinearMap.zero_apply]

end

/-- Taking the locally nilpotent part commutes with linear maps
intertwining the original operators. -/
theorem locallyFiniteNilpotentPart_natural {f : End ℂ V} {g : End ℂ W}
    (hf : (⨆ a : ℂ, f.maxGenEigenspace a) = ⊤) (hg : (⨆ a : ℂ, g.maxGenEigenspace a) = ⊤)
    (t : V →ₗ[ℂ] W) (ht : ∀ v, t (f v) = g (t v)) (v : V) :
    t (locallyFiniteNilpotentPart f hf v) = locallyFiniteNilpotentPart g hg (t v) := by
  have hv : v ∈ ⨆ a : ℂ, f.maxGenEigenspace a := hf.symm ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem a v hv =>
      rw [locallyFiniteNilpotentPart_apply_of_mem f hf a hv,
        locallyFiniteNilpotentPart_apply_of_mem g hg a
          (map_maxGenEigenspace_of_intertwining t ht a hv), map_sub, ht, map_smul]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]

end ClassicalFPP
