import ClassicalFPP.SectionFourCompactLeviComplexEvaluation
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

noncomputable section
open Matrix WithConv TauCeti.GeneralLinear
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (r : ℕ) (c : Fin r → ℝ) (S : Type) [CommRing S] [Algebra ℂ S]
local notation "L" => compactLeviCoordinateAlgebra r c
local notation "B" => ℂ ⊗[ℝ] L

local instance compactLeviComplexPointGroup : Group (WithConv (B →ₐ[ℂ] S)) :=
  AlgHom.convGroupOfSemiring

/-- The original defining block determines every complexified compact
Levi point, including the inverse-determinant coordinate. -/
theorem compactLeviBlockCoordinate_ext {f g : B →ₐ[ℂ] S}
    (h : (compactLeviUniversalGeneralLinear r c).val.map f =
      (compactLeviUniversalGeneralLinear r c).val.map g) : f = g := by
  let ρ := (compactLeviGeneralLinearRestriction r c).toAlgHom
  have he : f.comp ρ = g.comp ρ := by
    apply coordinateHopfAlgebra_algHom_ext ℂ r
    intro i j
    have hu := congrArg (fun M : Matrix (Fin r) (Fin r) B ↦ M i j)
      (compactLeviGeneralLinearRestriction_matrix r c)
    change ρ (genericMatrix ℂ r i j) = (compactLeviUniversalGeneralLinear r c).val i j at hu
    rw [← genericMatrix_apply]
    change f (ρ (genericMatrix ℂ r i j)) = g (ρ (genericMatrix ℂ r i j))
    rw [hu]
    exact congrArg (fun M : Matrix (Fin r) (Fin r) S ↦ M i j) h
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := compactLeviGeneralLinearRestriction_surjective r c x
  exact AlgHom.congr_fun he y

def compactLeviBlockPoints : WithConv (B →ₐ[ℂ] S) →*
    Matrix.GeneralLinearGroup (Fin r) S :=
  (pointsMulEquiv (R := ℂ) (A := S) r).toMonoidHom.comp
    (BialgHom.mapDomain (compactLeviGeneralLinearRestriction r c))

theorem compactLeviBlockPoints_matrix (p : WithConv (B →ₐ[ℂ] S)) :
    (compactLeviBlockPoints r c S p).val =
      (compactLeviUniversalGeneralLinear r c).val.map p.ofConv := by
  ext i j
  have hu := congrArg (fun M : Matrix (Fin r) (Fin r) B ↦ M i j)
    (compactLeviGeneralLinearRestriction_matrix r c)
  exact congrArg p.ofConv hu

theorem compactLeviBlockPoints_injective : Function.Injective (compactLeviBlockPoints r c S) := by
  intro p q hpq
  have hm := congrArg (fun g : Matrix.GeneralLinearGroup (Fin r) S ↦ g.val) hpq
  rw [compactLeviBlockPoints_matrix, compactLeviBlockPoints_matrix] at hm
  have hf : p.ofConv = q.ofConv := compactLeviBlockCoordinate_ext r c S hm
  simpa only [toConv_ofConv] using congrArg toConv hf

/-- Over every complex coefficient algebra the original compact Levi
complexification is exactly the general-linear signed-level centralizer. -/
theorem compactLeviBlockPoints_mem_range_iff (g : Matrix.GeneralLinearGroup (Fin r) S) :
    g ∈ (compactLeviBlockPoints r c S).range ↔
      Commute g.val (Matrix.diagonal (fun i ↦ algebraMap ℝ S (c i))) := by
  constructor
  · rintro ⟨p, rfl⟩
    have h := congrArg (fun M : Matrix (Fin r) (Fin r) B ↦ M.map p.ofConv)
      (compactLeviUniversalGeneralLinear_commute_diagonal r c).eq
    have hD : (Matrix.diagonal (fun i ↦ algebraMap ℝ B (c i))).map p.ofConv =
        Matrix.diagonal (fun i ↦ algebraMap ℝ S (c i)) := by
      rw [Matrix.diagonal_map (map_zero p.ofConv)]
      congr 1
      funext i
      exact (p.ofConv.restrictScalars ℝ).commutes (c i)
    rw [Matrix.map_mul, Matrix.map_mul, hD] at h
    rw [compactLeviBlockPoints_matrix]
    exact h
  · intro hg
    refine ⟨toConv (compactLeviComplexCoordinateEval r c g hg), ?_⟩
    apply Units.ext
    rw [compactLeviBlockPoints_matrix]
    exact compactLeviComplexCoordinateEval_upperBlock r c g hg

abbrev originalCompactLeviBlockGroup := (compactLeviBlockPoints r c S).range

def compactLeviBlockPointsEquiv : WithConv (B →ₐ[ℂ] S) ≃*
    originalCompactLeviBlockGroup r c S :=
  MonoidHom.ofInjective (compactLeviBlockPoints_injective r c S)

theorem compactLeviBlockPointsEquiv_matrix (p : WithConv (B →ₐ[ℂ] S)) :
    ((compactLeviBlockPointsEquiv r c S p).val).val =
      (compactLeviUniversalGeneralLinear r c).val.map p.ofConv :=
  compactLeviBlockPoints_matrix r c S p

end ClassicalFPP.SectionFour
