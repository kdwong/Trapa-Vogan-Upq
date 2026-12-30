import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.LinearMap.Star

noncomputable section

set_option autoImplicit false
set_option Elab.async false

open scoped ComplexConjugate

namespace ClassicalFPP

variable {V W J : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup J] [Module ℂ J]

/-- The form defined by the actual intertwiner and its conjugate-first pairing. -/
def intertwiningForm (B : W →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (A : V →ₗ[ℂ] W) :
    V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ := B.comp A

theorem intertwiningForm_ker (B : W →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : B.SeparatingLeft)
    (A : V →ₗ[ℂ] W) : (intertwiningForm B A).ker = A.ker := by
  ext v
  change B (A v) = 0 ↔ A v = 0
  constructor
  · intro h
    exact hB (A v) (fun w ↦ LinearMap.congr_fun h w)
  · intro h
    rw [h, map_zero]

/-- Descent to the original image, using the first isomorphism theorem. -/
def intertwinerImageForm (B : W →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : B.SeparatingLeft)
    (A : V →ₗ[ℂ] W) (hs : (intertwiningForm B A).IsSymm) :
    A.range →ₗ⋆[ℂ] A.range →ₗ[ℂ] ℂ :=
  let q := LinearMap.IsRefl.liftQ₂ (intertwiningForm B A) A.ker hs.isRefl
    (intertwiningForm_ker B hB A).symm.le
  (q.comp A.quotKerEquivRange.symm.toLinearMap).compl₂ A.quotKerEquivRange.symm.toLinearMap

theorem intertwinerImageForm_apply (B : W →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : B.SeparatingLeft)
    (A : V →ₗ[ℂ] W) (hs : (intertwiningForm B A).IsSymm) (v w : V) :
    intertwinerImageForm B hB A hs (A.rangeRestrict v) (A.rangeRestrict w) =
      intertwiningForm B A v w := by
  simp only [intertwinerImageForm, LinearMap.comp_apply, LinearMap.compl₂_apply,
    LinearEquiv.coe_coe]
  have h (x : V) : A.quotKerEquivRange.symm (A.rangeRestrict x) = A.ker.mkQ x :=
    A.quotKerEquivRange_symm_apply_image x _
  rw [h v, h w]
  rfl

theorem intertwinerImageForm_isSymm (B : W →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : B.SeparatingLeft)
    (A : V →ₗ[ℂ] W) (hs : (intertwiningForm B A).IsSymm) :
    (intertwinerImageForm B hB A hs).IsSymm := by
  constructor
  intro x y
  obtain ⟨v, rfl⟩ := A.surjective_rangeRestrict x
  obtain ⟨w, rfl⟩ := A.surjective_rangeRestrict y
  simpa only [intertwinerImageForm_apply] using hs.eq v w

theorem intertwinerImageForm_nondegenerate (B : W →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hB : B.SeparatingLeft) (A : V →ₗ[ℂ] W) (hs : (intertwiningForm B A).IsSymm) :
    (intertwinerImageForm B hB A hs).Nondegenerate := by
  have hl : (intertwinerImageForm B hB A hs).SeparatingLeft := by
    intro x hx
    obtain ⟨v, rfl⟩ := A.surjective_rangeRestrict x
    apply Subtype.ext
    exact hB (A v) fun w ↦ (intertwinerImageForm_apply B hB A hs v w).symm.trans
      (hx (A.rangeRestrict w))
  exact ⟨hl, fun x hx ↦ hl x fun y ↦
    (intertwinerImageForm_isSymm B hB A hs).eq_iff.mpr (hx y)⟩

/-- Transport to the independently specified quotient through the supplied image isomorphism. -/
def selectedImageForm (B : W →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : B.SeparatingLeft)
    (A : V →ₗ[ℂ] W) (hs : (intertwiningForm B A).IsSymm) (e : A.range ≃ₗ[ℂ] J) :
    J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ :=
  ((intertwinerImageForm B hB A hs).comp e.symm.toLinearMap).compl₂ e.symm.toLinearMap

theorem selectedImageForm_apply (B : W →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : B.SeparatingLeft)
    (A : V →ₗ[ℂ] W) (hs : (intertwiningForm B A).IsSymm) (e : A.range ≃ₗ[ℂ] J)
    (v w : V) :
    selectedImageForm B hB A hs e (e (A.rangeRestrict v)) (e (A.rangeRestrict w)) =
      intertwiningForm B A v w := by
  simpa only [selectedImageForm, LinearMap.comp_apply, LinearMap.compl₂_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply] using intertwinerImageForm_apply B hB A hs v w

theorem selectedImageForm_isSymm (B : W →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : B.SeparatingLeft)
    (A : V →ₗ[ℂ] W) (hs : (intertwiningForm B A).IsSymm) (e : A.range ≃ₗ[ℂ] J) :
    (selectedImageForm B hB A hs e).IsSymm :=
  ⟨fun x y ↦ (intertwinerImageForm_isSymm B hB A hs).eq (e.symm x) (e.symm y)⟩

theorem selectedImageForm_nondegenerate (B : W →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hB : B.SeparatingLeft) (A : V →ₗ[ℂ] W) (hs : (intertwiningForm B A).IsSymm)
    (e : A.range ≃ₗ[ℂ] J) : (selectedImageForm B hB A hs e).Nondegenerate := by
  constructor
  · intro x hx
    apply e.symm.injective
    rw [map_zero]
    apply (intertwinerImageForm_nondegenerate B hB A hs).1
    intro y
    simpa only [selectedImageForm, LinearMap.comp_apply, LinearMap.compl₂_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] using hx (e y)
  · intro x hx
    apply e.symm.injective
    rw [map_zero]
    apply (intertwinerImageForm_nondegenerate B hB A hs).2
    intro y
    simpa only [selectedImageForm, LinearMap.comp_apply, LinearMap.compl₂_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] using hx (e y)

theorem selectedImage_nonzero_of_diagonal_ne_zero (B : W →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (A : V →ₗ[ℂ] W) (e : A.range ≃ₗ[ℂ] J) {v : V}
    (hv : intertwiningForm B A v v ≠ 0) : e (A.rangeRestrict v) ≠ 0 := by
  intro hz
  have hA : A v = 0 := congrArg Subtype.val (e.injective (hz.trans (map_zero e).symm))
  exact hv (by change B (A v) v = 0; rw [hA, map_zero, LinearMap.zero_apply])

end ClassicalFPP
