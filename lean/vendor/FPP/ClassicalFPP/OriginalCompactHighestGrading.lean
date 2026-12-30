import ClassicalFPP.RationalCompactGKModule
import ClassicalFPP.ConnectedLieSubspaces
import ClassicalFPP.MatrixHighestGrading
import ClassicalFPP.SectionFourOriginalMatrixHighest

noncomputable section

open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option maxRecDepth 4000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (n : ℕ)
local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) := isKilling_sp
local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin (n + 1)) ℝ) :=
  isKilling_complexification

variable (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (n + 1)))
  (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))

local notation "P" => originalSymplecticCartanPair (n + 1)
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra (n + 1)
local notation "F" => originalNativeCompactLieEquiv (n + 1)
local notation "T" => (P).compactTypeGKModule hA δ
local notation "M" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
local notation "ρ" => originalCompactMatrixAction (n + 1) δ.action
local notation "aK" => (P).compactRationalAction δ.action

include hA

/-- The canonical compact pair action is the original native matrix
action through the original compact Lie equivalence. -/
theorem originalCompactType_pairAction_matrix (Y : (P).k) :
    (ρ) ((F) Y) = (T).action Y := by
  exact congrArg (fun X : (P).k ↦ (aK) X) ((F).symm_apply_apply Y)

/-- Every original compact type has an irreducible native matrix
differential, proved from algebraic connectedness alone. -/
theorem originalCompactType_matrixLieIrreducible_algebraic
    (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1) :
    letI := LieRingModule.compLieHom (Fin δ.dim → ℂ) (ρ)
    letI := LieModule.compLieHom (Fin δ.dim → ℂ) (ρ)
    LieModule.IsIrreducible ℂ (M) (Fin δ.dim → ℂ) := by
  let a : (P).k →ₗ⁅ℂ⁆ Module.End ℂ (Fin δ.dim → ℂ) := aK
  letI := LieRingModule.compLieHom (Fin δ.dim → ℂ) a
  letI := LieModule.compLieHom (Fin δ.dim → ℂ) a
  letI : LieModule.IsIrreducible ℂ (P).k (Fin δ.dim → ℂ) :=
    (P).compactType_lieIrreducible_of_connected hA (T) hconn
      ((P).compactTypeGKModule_irreducible hA δ)
  let b : (M) →ₗ⁅ℂ⁆ Module.End ℂ (Fin δ.dim → ℂ) := (ρ)
  letI := LieRingModule.compLieHom (Fin δ.dim → ℂ) b
  letI := LieModule.compLieHom (Fin δ.dim → ℂ) b
  letI : Nontrivial (Fin δ.dim → ℂ) := δ.simple.1
  apply LieModule.IsIrreducible.mk
  intro S hS
  let N : LieSubmodule ℂ (P).k (Fin δ.dim → ℂ) :=
    { S.toSubmodule with
      lie_mem := by
        intro Y v hv
        change a Y v ∈ S
        have hs : b ((F) Y) v ∈ S := S.lie_mem (x := (F) Y) hv
        exact (congrArg (fun a ↦ a v)
          (originalCompactType_pairAction_matrix n hA δ Y)) ▸ hs }
  have hN : N ≠ ⊥ := fun he ↦ hS (LieSubmodule.toSubmodule_injective
    (congrArg (fun U : LieSubmodule ℂ (P).k (Fin δ.dim → ℂ) ↦ U.toSubmodule) he))
  have ht : N = ⊤ := (eq_bot_or_eq_top N).resolve_left hN
  exact LieSubmodule.toSubmodule_injective
    (congrArg (fun U : LieSubmodule ℂ (P).k (Fin δ.dim → ℂ) ↦ U.toSubmodule) ht)

/-- Every dominant original compact grading has its actual eigenspace
decomposition and the prescribed maximal eigenvalue on the same compact type. -/
theorem originalCompactType_diagonalGrading
    (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (ν : Fin (n + 1) → ℤ)
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ))))
    (c : Fin (n + 1) → ℝ) (hc : Antitone c) :
    let G : (P).k := ⟨originalNativeParameterElement (n + 1) c,
      originalNativeParameterElement_compact (n + 1) c⟩
    let z : ℂ := ∑ i, (ν i : ℂ) * (c i : ℂ)
    (⨆ t : ℂ, ((aK) G).eigenspace t) = ⊤ ∧
      ((aK) G).eigenspace z ≠ ⊥ ∧
      ∀ t : ℂ, z.re < t.re → ((aK) G).eigenspace t = ⊥ := by
  letI := LieRingModule.compLieHom (Fin δ.dim → ℂ) (ρ)
  letI := LieModule.compLieHom (Fin δ.dim → ℂ) (ρ)
  letI : LieModule.IsIrreducible ℂ (M) (Fin δ.dim → ℂ) :=
    originalCompactType_matrixLieIrreducible_algebraic n hA δ hconn
  obtain ⟨v, hv, hD, hE⟩ := originalCompactMatrixAction_hasHighestWeight (n + 1) δ ν hδ
  have hcart (H : matrixDiagonalLie (n + 1)) :
      ⁅(H : M), v⁆ = matrixRowWeight (n + 1) (fun i ↦ (ν i : ℂ)) H • v := by
    have h := hD H.val.diag
    change (ρ) (Matrix.diagonal H.val.diag) v =
      (∑ i, (ν i : ℂ) * H.val i i) • v at h
    change (ρ) H.val v = (∑ i, (ν i : ℂ) * H.val i i) • v
    rw [H.property.diagonal_diag] at h
    exact h
  let G : (P).k := ⟨originalNativeParameterElement (n + 1) c,
    originalNativeParameterElement_compact (n + 1) c⟩
  let assertion (U : Module.End ℂ (Fin δ.dim → ℂ)) : Prop :=
    (⨆ t : ℂ, U.eigenspace t) = ⊤ ∧
      U.eigenspace (∑ i, (ν i : ℂ) * (c i : ℂ)) ≠ ⊥ ∧
      ∀ t : ℂ, (∑ i, (ν i : ℂ) * (c i : ℂ)).re < t.re → U.eigenspace t = ⊥
  have hm : assertion ((ρ) (Matrix.diagonal (fun i ↦ (c i : ℂ)))) :=
    matrixHighest_diagonalGrading (fun i ↦ (ν i : ℂ)) c hc v hv hcart hE
  have he : (ρ) (Matrix.diagonal (fun i ↦ (c i : ℂ))) = (aK) G := by
    rw [← originalNativeCompactLieEquiv_parameter (n + 1) c]
    exact originalCompactType_pairAction_matrix n hA δ G
  exact (congrArg assertion he).mp hm

/-- The actual signed-content parabolic grading satisfies the same
decomposition and maximality on every prescribed original compact highest type. -/
theorem originalContentCompactType_grading
    (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (μ : Fin (n + 1) → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
    (ν : Fin (n + 1) → ℤ)
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (ν i : ℂ)))) :
    let Q := originalContentParabolic (n + 1) μ hμ hc
    let z : ℂ := ∑ i, (ν i : ℂ) * (signedContent μ i : ℂ)
    (⨆ t : ℂ, ((aK) Q.compactGradingElement).eigenspace t) = ⊤ ∧
      ((aK) Q.compactGradingElement).eigenspace z ≠ ⊥ ∧
      ∀ t : ℂ, z.re < t.re → ((aK) Q.compactGradingElement).eigenspace t = ⊥ := by
  exact originalCompactType_diagonalGrading n hA δ hconn ν hδ (signedContent μ)
    (signedContent_antitone μ hμ)

end ClassicalFPP.SectionFour
