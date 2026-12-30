import ClassicalFPP.SectionSixWeightedUnitary
import Mathlib.Algebra.Group.Commute.Units

/-! Realification of the unitary groups on positive rotation spaces. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

def starFormPreservingUnits {R : Type*} [Ring R] [StarRing R] (D : R) : Subgroup Rˣ where
  carrier := {g | star (g : R) * D * (g : R) = D}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change star ((g : R) * (h : R)) * D * ((g : R) * (h : R)) = D
    calc
      _ = star (h : R) * (star (g : R) * D * (g : R)) * (h : R) := by
        rw [star_mul]
        simp only [mul_assoc]
      _ = D := by rw [hg, hh]
  inv_mem' := by
    intro g hg
    change star (↑g⁻¹ : R) * D * (↑g⁻¹ : R) = D
    calc
      _ = star (↑g⁻¹ : R) * (star (g : R) * D * (g : R)) * (↑g⁻¹ : R) := by rw [hg]
      _ = star ((g : R) * (↑g⁻¹ : R)) * D * ((g : R) * (↑g⁻¹ : R)) := by
        rw [star_mul]
        simp only [mul_assoc]
      _ = D := by simp

def unitsCentralizer {R : Type*} [Monoid R] (T : R) : Subgroup Rˣ where
  carrier := {g | Commute (g : R) T}
  one_mem' := Commute.one_left _
  mul_mem' := fun hg hh ↦ hg.mul_left hh
  inv_mem' := fun hg ↦ hg.units_inv_left

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "C[" ι "]" => Matrix ι ι ℂ
local notation "M[" ι "]" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ

def unitarySignatureGroup (D : Matrix I I ℝ) : Subgroup C[I]ˣ :=
  starFormPreservingUnits (D.map (algebraMap ℝ ℂ))

def unitaryWeightedGroup (D : Matrix I I ℝ) (c : I → ℝ) : Subgroup C[I]ˣ :=
  unitarySignatureGroup D ⊓ unitsCentralizer (complexRotationDiagonal c)

def orthogonalWeightedGroup (D : Matrix I I ℝ) (c : I → ℝ) : Subgroup M[I]ˣ :=
  starFormPreservingUnits (doubledRealForm D) ⊓ unitsCentralizer (weightedRotation c)

theorem realification_preserves_form_iff (D : Matrix I I ℝ) (X : C[I]) :
    (complexMatrixRealification X)ᵀ * doubledRealForm D * complexMatrixRealification X =
      doubledRealForm D ↔ star X * D.map (algebraMap ℝ ℂ) * X = D.map (algebraMap ℝ ℂ) := by
  have he : complexMatrixRealification (star X * D.map (algebraMap ℝ ℂ) * X) =
      (complexMatrixRealification X)ᵀ * doubledRealForm D * complexMatrixRealification X := by
    rw [map_mul, map_mul, complexMatrixRealification_star, realification_real_matrix]
  rw [← he, ← realification_real_matrix, complexMatrixRealification_injective.eq_iff]

def unitaryWeightedGroupHom (D : Matrix I I ℝ) (c : I → ℝ) :
    unitaryWeightedGroup D c →* orthogonalWeightedGroup D c where
  toFun g := ⟨Units.map complexMatrixRealification.toMonoidHom g.val,
    (realification_preserves_form_iff D (g.val : C[I])).mpr g.property.1,
    (realification_commute_weightedRotation_iff c (g.val : C[I])).mpr g.property.2⟩
  map_one' := Subtype.ext (map_one (Units.map complexMatrixRealification.toMonoidHom))
  map_mul' g h := Subtype.ext (map_mul (Units.map complexMatrixRealification.toMonoidHom) g.val h.val)

theorem unitaryWeightedGroupHom_bijective (D : Matrix I I ℝ) (c : I → ℝ)
    (hc : ∀ i, 0 < c i) : Function.Bijective (unitaryWeightedGroupHom D c) := by
  constructor
  · intro g h he
    apply Subtype.ext
    apply Units.ext
    exact complexMatrixRealification_injective
      (congrArg (fun a : orthogonalWeightedGroup D c ↦ (a.val : M[I])) he)
  · intro g
    have hJ : Commute (g.val : M[I]) (Matrix.J I ℝ) :=
      commute_weightedRotation_implies_commute_J c hc _ g.property.2
    obtain ⟨X, hX⟩ := exists_realification_of_commute_J (g.val : M[I]) hJ
    obtain ⟨Y, hY⟩ := exists_realification_of_commute_J (↑g.val⁻¹ : M[I]) hJ.units_inv_left
    have hXY : X * Y = 1 := by
      apply complexMatrixRealification_injective
      rw [map_mul, map_one, hX, hY]
      exact g.val.val_inv
    have hYX : Y * X = 1 := by
      apply complexMatrixRealification_injective
      rw [map_mul, map_one, hX, hY]
      exact g.val.inv_val
    let u : C[I]ˣ := ⟨X, Y, hXY, hYX⟩
    have hu : u ∈ unitaryWeightedGroup D c := by
      constructor
      · apply (realification_preserves_form_iff D X).mp
        rw [hX]
        exact g.property.1
      · apply (realification_commute_weightedRotation_iff c X).mp
        rw [hX]
        exact g.property.2
    refine ⟨⟨u, hu⟩, Subtype.ext (Units.ext ?_)⟩
    exact hX

def unitaryWeightedGroupEquiv (D : Matrix I I ℝ) (c : I → ℝ) (hc : ∀ i, 0 < c i) :
    unitaryWeightedGroup D c ≃* orthogonalWeightedGroup D c :=
  MulEquiv.ofBijective (unitaryWeightedGroupHom D c) (unitaryWeightedGroupHom_bijective D c hc)

theorem unitaryWeightedGroupEquiv_apply (D : Matrix I I ℝ) (c : I → ℝ)
    (hc : ∀ i, 0 < c i) (g : unitaryWeightedGroup D c) :
    ((unitaryWeightedGroupEquiv D c hc g).val : M[I]) =
      complexMatrixRealification (g.val : C[I]) := rfl

end ClassicalFPP.SectionSix
