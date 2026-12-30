import ClassicalFPP.SectionFourCompactLeviEvaluation

noncomputable section
open Matrix WithConv Langlands.ClassicalAndExceptionalGroups TauCeti.GeneralLinear
open ClassicalFPP.SectionSix

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable (r : ℕ) (c : Fin r → ℝ) (S : Type) [CommRing S] [Algebra ℝ S]
local notation "L" => compactLeviCoordinateAlgebra r c
local notation "Idx" => Fin r ⊕ Fin r

def compactLeviPointMatrix (p : L →ₐ[ℝ] S) : Matrix Idx Idx S :=
  (compactLeviGenericMatrix r c).map p

theorem compactLeviPointMatrix_symplectic (p : L →ₐ[ℝ] S) :
    compactLeviPointMatrix r c S p ∈ Matrix.symplecticGroup (Fin r) S :=
  SymplecticGroup.map_mem (SymplecticGroup.mem_iff'.mpr (compactLeviGenericMatrix_symplectic r c)) p

theorem compactLeviPointMatrix_orthogonal (p : L →ₐ[ℝ] S) :
    (compactLeviPointMatrix r c S p).transpose * compactLeviPointMatrix r c S p = 1 := by
  have h := congrArg (fun A : Matrix Idx Idx L ↦ A.map p)
    (compactLeviGenericMatrix_orthogonal r c)
  have h1 : (1 : Matrix Idx Idx L).map p = 1 := Matrix.map_one _ (map_zero p) (map_one p)
  rw [Matrix.map_mul, Matrix.transpose_map, h1] at h
  exact h

theorem compactLeviPointMatrix_commute_rotation (p : L →ₐ[ℝ] S) :
    Commute (compactLeviPointMatrix r c S p)
      ((weightedRotation c).map (algebraMap ℝ S)) := by
  have hH : ((weightedRotation c).map (algebraMap ℝ L)).map p =
      (weightedRotation c).map (algebraMap ℝ S) := by
    ext i j
    exact p.commutes (weightedRotation c i j)
  have h := congrArg (fun A : Matrix Idx Idx L ↦ A.map p)
    (compactLeviGenericMatrix_commute_rotation r c).eq
  rw [Matrix.map_mul, Matrix.map_mul, hH] at h
  exact h

/-- The original real Hopf quotient gives the actual multiplicative
matrix realization of every coefficient-algebra-valued point. -/
def compactLeviGeneralLinearPoints : WithConv (L →ₐ[ℝ] S) →*
    Matrix.GeneralLinearGroup (Fin (r + r)) S :=
  (pointsMulEquiv (R := ℝ) (A := S) (r + r)).toMonoidHom.comp
    (BialgHom.mapDomain (compactLeviQuotient r c).hom)

theorem compactLeviGeneralLinearPoints_blocks (p : WithConv (L →ₐ[ℝ] S)) :
    toSymplecticBlocks r S (compactLeviGeneralLinearPoints r c S p).val =
      compactLeviPointMatrix r c S p.ofConv := rfl

theorem compactLeviGeneralLinearPoints_injective :
    Function.Injective (compactLeviGeneralLinearPoints r c S) := by
  intro p q hpq
  have hm := congrArg (fun g : Matrix.GeneralLinearGroup (Fin (r + r)) S ↦
    toSymplecticBlocks r S g.val) hpq
  rw [compactLeviGeneralLinearPoints_blocks, compactLeviGeneralLinearPoints_blocks] at hm
  have hf : p.ofConv = q.ofConv := compactLeviCoordinate_ext r c hm
  simpa only [toConv_ofConv] using congrArg toConv hf

/-- The full range is EXACTLY the original simultaneous symplectic,
orthogonal and rotation-centralizer equations, over every real algebra. -/
theorem compactLeviGeneralLinearPoints_mem_range_iff
    (g : Matrix.GeneralLinearGroup (Fin (r + r)) S) :
    g ∈ (compactLeviGeneralLinearPoints r c S).range ↔
      (toSymplecticBlocks r S g.val ∈ Matrix.symplecticGroup (Fin r) S) ∧
      (toSymplecticBlocks r S g.val).transpose * toSymplecticBlocks r S g.val = 1 ∧
      Commute (toSymplecticBlocks r S g.val) ((weightedRotation c).map (algebraMap ℝ S)) := by
  constructor
  · rintro ⟨p, rfl⟩
    rw [compactLeviGeneralLinearPoints_blocks]
    exact ⟨compactLeviPointMatrix_symplectic r c S p.ofConv,
      compactLeviPointMatrix_orthogonal r c S p.ofConv,
      compactLeviPointMatrix_commute_rotation r c S p.ofConv⟩
  · rintro ⟨hX, hO, hH⟩
    let X := toSymplecticBlocks r S g.val
    let p := compactLeviCoordinateEval r c X hX hO hH
    refine ⟨toConv p, ?_⟩
    apply Units.ext
    apply (toSymplecticBlocks r S).injective
    rw [compactLeviGeneralLinearPoints_blocks]
    change (compactLeviGenericMatrix r c).map p = X
    exact compactLeviCoordinateEval_matrix r c X hX hO hH

/-- The closed subgroup of the ORIGINAL general linear group defined by
the three proven form and centralizer equations. -/
abbrev originalCompactLeviMatrixGroup := (compactLeviGeneralLinearPoints r c S).range

def compactLeviPointsEquiv : WithConv (L →ₐ[ℝ] S) ≃* originalCompactLeviMatrixGroup r c S :=
  MonoidHom.ofInjective (compactLeviGeneralLinearPoints_injective r c S)

theorem compactLeviPointsEquiv_matrix (p : WithConv (L →ₐ[ℝ] S)) :
    toSymplecticBlocks r S ((compactLeviPointsEquiv r c S p).val).val =
      compactLeviPointMatrix r c S p.ofConv := rfl

end ClassicalFPP.SectionFour
