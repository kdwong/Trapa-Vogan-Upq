import Upq.Aq.ScalarTwist

/-! # The algebra homomorphism defined by the middle block and the two
exterior characters, with the determinant of the nilradical -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}
open Langlands.RealCoveringGroups CategoryTheory
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "lift" => UniversalEnvelopingAlgebra.lift ℂ
namespace Relative.ProductCoordinates
variable {p' q' : ℕ} {H : UnitaryPair p' q'} {e : ℤ} {hn : 0 < p+q} {ha : 0 < m+n}
  {X : Representations.{0} G.pair} {P : Parabolic H (frame p q m n e hn ha)}
  {Z : Representations.{0} P.pair} (C : ProductCoordinates X Z)
local notation "M" => UnitaryMatrixLie p q

def actionMap := (inc C.middleMap).comp (characterTranslation P.scalarTwist 1)

theorem action_ι (x : P.levi) :
    C.actionMap (ι x) = ι (C.middleMap x) + algebraMap ℂ (U M) (P.scalarTwist x) := by
  rw [actionMap,AlgHom.comp_apply,characterTranslation_ι,one_mul,map_add,
    TauCeti.UniversalEnvelopingAlgebra.map_ι,AlgHom.commutes]

theorem action_middle (i j : Fin (p+q)) :
    C.actionMap (ι (P.N.projection (P.root (C.middle_block i j).le))) =
      ι (Matrix.single i j (1:ℂ)) := by
  rw [C.action_ι,P.scalarTwist_root (C.middle_block i j),Parabolic.weight,
    (C.middle_weight i).1,(C.middle_weight i).2,add_zero,Int.cast_zero,ite_self,map_zero,add_zero]
  exact congrArg (ι) (C.middle_single i j)

theorem action_outer (i j : Fin (p'+q')) (hi : (P.layout.block i).val ≠ 1)
    (h : P.layout.block i = P.layout.block j) :
    C.actionMap (ι (P.N.projection (P.root h.le))) =
      algebraMap ℂ (U M) (if i = j then (P.weight i : ℂ) else 0) := by
  rw [C.action_ι,P.scalarTwist_root h,C.middle_outer hi h,map_zero,zero_add]

section
/-! ## The middle block on the Levi center -/

theorem middle_surjective : Function.Surjective C.middleMap := by
  intro x
  refine ⟨∑ i, ∑ j, x i j • P.N.projection (P.root (C.middle_block i j).le), ?_⟩
  simp only [map_sum,map_smul,C.middle_single,Matrix.smul_single,smul_eq_mul,mul_one]
  exact (Matrix.matrix_eq_sum_single x).symm

theorem central (a : Subalgebra.center ℂ (U P.levi)) :
    C.actionMap a.val ∈ Subalgebra.center ℂ (U M) := by
  have h : Function.Surjective C.actionMap :=
    (TauCeti.UniversalEnvelopingAlgebra.map_surjective_of_surjective ℂ C.middleMap
      C.middle_surjective).comp (characterTranslationEquiv P.scalarTwist 1).surjective
  apply Subalgebra.mem_center_iff.mpr
  intro w
  obtain ⟨v,rfl⟩ := h w
  rw [← map_mul,← map_mul,Subalgebra.mem_center_iff.mp a.property]

theorem action_enveloping (a : U P.levi) (v : X.V) :
    lift (P.normalized Z) a (C.f v) =
      C.f (lift (G.coords.matrixAction X) (C.actionMap a) v) := by
  symm
  refine Langlands.HarishChandra.intertwines_of_generators
    ((lift (G.coords.matrixAction X)).comp C.actionMap) (lift (P.normalized Z)) C.f ?_ a v
  intro x w
  rw [AlgHom.comp_apply]
  symm
  rw [UniversalEnvelopingAlgebra.lift_ι_apply,C.action_ι,map_add,LinearMap.add_apply,
    UniversalEnvelopingAlgebra.lift_ι_apply,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply,Module.End.one_apply]
  change P.normalized Z x (C.f w) = C.f (_ + P.scalarTwist x • w)
  rw [C.f.map_add,C.f.map_smul,P.normalized_apply,C.action,P.scalarTwist_eq,add_smul,add_assoc]
  rfl

open Central

local notation "pr" => ParabolicPBW.projection
  (IsCompl.symm (matrix_opposite_triangular_isCompl (p+q))) (lowerDiagonalProjection (p+q))

def μ (f : Fin (p+q) → ℤ) : U P.levi →ₗ[ℂ] ℂ :=
  (matrixCartanEvaluation _ (highest _ f)).toLinearMap.comp
    ((pr).comp C.actionMap.toLinearMap)

theorem μ_one (f : Fin (p+q) → ℤ) : C.μ f 1 = 1 := by
  rw [μ,LinearMap.comp_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply,map_one,ParabolicPBW.projection_one,map_one]

theorem μ_center {f : Fin (p+q) → ℤ}
    (hf : HasInfinitesimalCharacter (G.coords.matrixAction X) (character f))
    (a : Subalgebra.center ℂ (U P.levi)) (v : Z.V) :
    lift (P.normalized Z) a.val v = C.μ f a.val • v := by
  obtain ⟨w,rfl⟩ := C.f.surjective v
  rw [C.action_enveloping]
  have he := hf ⟨C.actionMap a.val,C.central a⟩ w
  rw [show lift (G.coords.matrixAction X) (C.actionMap a.val) w = C.μ f a.val • w from he,
    C.f.map_smul]

/-! ## Evaluation of the middle and outer root vectors -/

variable (f : Fin (p+q) → ℤ)

theorem μ_mul (x : U P.levi) (v : U P.levi) :
    C.μ f (x*v) = matrixCartanEvaluation _ (highest _ f)
      ((pr) (C.actionMap x * C.actionMap v)) := by
  rw [← map_mul]
  rfl

theorem μ_lower (i j : Fin (p+q)) (h : j < i) (v : U P.levi) :
    C.μ f (ι (P.N.projection (P.root (C.middle_block i j).le)) * v) = 0 := by
  rw [C.μ_mul,C.action_middle]
  have ht : ι (Matrix.single i j (1 : ℂ)) * C.actionMap v ∈ rightIdeal (matrixLowerStrictLie _) :=
    Submodule.subset_span ⟨matrixLowerBasis _ ⟨(i,j),h⟩,C.actionMap v,by rw [matrixLowerBasis_single]⟩
  rw [pbwProjection_kills_positive_span (matrix_opposite_triangular_isCompl _).symm
    (lowerDiagonalProjection _) (matrixLowerStrict_le_lower _) (lowerDiagonalProjection_kills _) _ ht,
    map_zero]

theorem μ_diag (i : Fin (p+q)) (v : U P.levi) :
    C.μ f (ι (P.N.projection (P.root (C.middle_block i i).le)) * v) =
      highest _ f i * C.μ f v := by
  rw [C.μ_mul,C.action_middle]
  let j := LieSubalgebra.inclusion (matrixDiagonal_le_lower (p+q))
  have he : inc (matrixLowerLie (p+q)).incl (ι (j (matrixDiagonalUnit _ i))) =
      ι (Matrix.single i i (1 : ℂ)) := by
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι]
    exact congrArg ι (matrixDiagonalUnit_coe _ _)
  rw [← he,ParabolicPBW.projection_left,TauCeti.UniversalEnvelopingAlgebra.map_ι,
    lowerDiagonalProjection_restrict,map_mul]
  have h : matrixCartanEvaluation _ (highest _ f) (ι (matrixDiagonalUnit _ i)) =
      highest _ f i := by
    rw [matrixCartanEvaluation,UniversalEnvelopingAlgebra.lift_ι_apply]
    exact matrixRowWeight_diagonalUnit _ _ _
  rw [h]
  rfl

theorem μ_outer (i j : Fin (p'+q')) (hi : (P.layout.block i).val ≠ 1)
    (h : P.layout.block i = P.layout.block j) (v : U P.levi) :
    C.μ f (ι (P.N.projection (P.root h.le)) * v) =
      (if i = j then (P.weight i : ℂ) else 0) * C.μ f v := by
  rw [C.μ_mul,C.action_outer i j hi h,← Algebra.smul_def,map_smul,map_smul,smul_eq_mul]
  rfl
end

end Relative.ProductCoordinates
end Upq.Aq

end
