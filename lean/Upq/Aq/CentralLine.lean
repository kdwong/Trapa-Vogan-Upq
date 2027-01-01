import Upq.Aq.TriangularLine
import Mathlib.Algebra.Lie.Matrix

/-! # The infinitesimal character on the inducing coefficient -/

noncomputable section
open ClassicalFPP ClassicalFPP.Representations CategoryTheory Finset
open scoped Classical TensorProduct
namespace Upq.Aq.Vogan.Data
open Upq.Aq.BlockInduction
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 850000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {p q : ℕ} {G : UnitaryPair p q}
  {B H : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing H] [HopfAlgebra ℂ H]
  {D : Data p q} {c : Chamber}
  (Q : G.coords.BlockInductionCoordinates D.layout B H)
  {Z : Representations.{0} Q.leviPair}

open ClassicalFPP.SectionFour Langlands.RealCoveringGroups
open UniversalEnvelopingAlgebra
local notation "M" => UnitaryMatrixLie p q
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "I" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

def rearrange (σ : Equiv.Perm (Fin (p+q))) : (M) →ₗ⁅ℂ⁆ G.g :=
  G.coords.lie.symm.toLieHom.comp
    ((Matrix.lieConj Q.splitBasis.val Q.splitBasis.invertible).toLieHom.comp
      (Matrix.reindexLieEquiv σ).toLieHom)

theorem rearrange_unit (σ : Equiv.Perm (Fin (p+q))) (i j) :
    rearrange Q σ (Matrix.single i j 1) = splitUnit Q (σ i) (σ j) := by
  simp only [rearrange,LieHom.comp_apply,LieEquiv.coe_toLieHom,Matrix.reindexLieEquiv_apply,
    Matrix.reindex_apply,Matrix.submatrix_single_equiv,Matrix.lieConj_apply]
  rfl

theorem rearrange_center (σ : Equiv.Perm (Fin (p+q))) (z : Subalgebra.center ℂ (U G.g)) :
    (I) (rearrange Q σ) (envelopingCenterMapOfLieEquiv G.coords.lie z).val = z.val := by
  rw [rearrange,TauCeti.UniversalEnvelopingAlgebra.map_comp,AlgHom.comp_apply,
    TauCeti.UniversalEnvelopingAlgebra.map_comp,AlgHom.comp_apply,
    matrixPermutation_envelopingCenter_fixed,matrixInner_envelopingCenter_fixed _ Q.splitBasis _
      (fun X ↦ by rw [LieEquiv.coe_toLieHom,Matrix.lieConj_apply,Matrix.coe_units_inv])]
  exact (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ G.coords.lie).symm_apply_apply z.val

def row (c : Chamber) (e : Fin (p+q) ≃ D.Index) (i : Fin (p+q)) : ℝ :=
  D.lambda (e i).1 + c.apply (D.radial (e i))

def centerValue {G : UnitaryPair p q} (c : Chamber) (e : Fin (p+q) ≃ D.Index) :=
  (matrixShiftedCartanCharacter (p+q) (lowerCartanProjection _)
    (fun i ↦ (row c e i : ℂ))).comp (envelopingCenterMapOfLieEquiv G.coords.lie)

open private ClassicalFPP.RationalCoinduction.enveloping_lift_comp
  from ClassicalFPP.RationalCoinductionPartialEvaluation in
theorem central_coefficient (h : D.Standard) {W : Representations.{0} Q.borelPair}
    {f : Z.V →ₗ[ℂ] W.V} {b : (coind Q Z).V →ₗ[ℂ] Z.V}
    (hb : Evaluation Q (Z := Z) b) (hf : ∀ (x : Q.borel) v,
      f (Z.action (LieSubalgebra.inclusion Q.borel_le x) v) = borelValue Q c x • f v)
    {σ : Equiv.Perm (Fin (p+q))} (ho : D.Ordered (σ.trans Q.order))
    (z : Subalgebra.center ℂ (U G.g)) (v : (coind Q Z).V) :
    f (b (lift ℂ (coind Q Z).action z.val v)) =
      centerValue (G := G) c (σ.trans Q.order) z • f (b v) := by
  let δ := (coind Q Z).action.comp (rearrange Q σ)
  let η (i : Fin (p+q)) := (row c (σ.trans Q.order) i : ℂ) - matrixStandardRho (p+q) i
  by_contra hn
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ (sub_ne_zero.mpr hn)
  let F := (l.comp f).comp b
  have he := Central.triangular_coefficient _ δ F η (by
      intro i j hij w
      simp only [δ,F,LinearMap.comp_apply,LieHom.comp_apply,rearrange_unit,
        nilpotent Q h hb hf ho hij,map_zero])
    (by
      intro i w
      simp only [δ,F,LinearMap.comp_apply,LieHom.comp_apply,rearrange_unit,
        semisimple Q h hb hf ho,map_smul]
      rfl)
    (envelopingCenterMapOfLieEquiv G.coords.lie z) v
  unfold δ at he
  rw [ClassicalFPP.RationalCoinduction.enveloping_lift_comp,AlgHom.comp_apply,
    rearrange_center] at he
  rw [map_sub,map_smul] at hl
  exact one_ne_zero (hl.symm.trans (sub_eq_zero.mpr he))

end Upq.Aq.Vogan.Data
end
