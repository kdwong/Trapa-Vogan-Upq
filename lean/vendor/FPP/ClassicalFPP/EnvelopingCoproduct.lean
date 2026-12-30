import ClassicalFPP.EnvelopingChainResolution
import ClassicalFPP.EnvelopingCoaction

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g h : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "i" => UniversalEnvelopingAlgebra.ι ℂ
local notation "𝕌" => U g
local notation "T" => 𝕌 ⊗[ℂ] 𝕌
local notation "left" => (Algebra.TensorProduct.includeLeft : 𝕌 →ₐ[ℂ] T)
local notation "right" => (Algebra.TensorProduct.includeRight : 𝕌 →ₐ[ℂ] T)
local notation "ε" => LieCochain.envelopingAugmentation (g := g)

private def diagonalEnvelopingGenerator : g →ₗ⁅ℂ⁆ T := by
  let L := (left).toLieHom.comp i
  let R := (right).toLieHom.comp i
  refine { toLinearMap := L.toLinearMap + R.toLinearMap, map_lie' := ?_ }
  intro x y
  have hLR (a b : g) : Commute (L a) (R b) :=
    (Commute.one_right (i a : 𝕌)).tmul (Commute.one_left (i b : 𝕌))
  have hL : ⁅L x, R y⁆ = 0 := sub_eq_zero.mpr (hLR x y)
  have hR : ⁅R x, L y⁆ = 0 := sub_eq_zero.mpr (hLR y x).symm
  change L ⁅x, y⁆ + R ⁅x, y⁆ = ⁅L x + R x, L y + R y⁆
  rw [L.map_lie, R.map_lie, add_lie, lie_add, lie_add, hL, hR, add_zero, zero_add]

/-- The enveloping coproduct induced by the primitive Lie generators. -/
def envelopingCoproduct : 𝕌 →ₐ[ℂ] T :=
  UniversalEnvelopingAlgebra.lift ℂ diagonalEnvelopingGenerator

@[simp] theorem envelopingCoproduct_ι (x : g) :
    envelopingCoproduct (i x) = (i x : 𝕌) ⊗ₜ[ℂ] (1 : 𝕌) + (1 : 𝕌) ⊗ₜ[ℂ] (i x : 𝕌) :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ x

local notation "Δ" => envelopingCoproduct (g := g)
local notation "aMap" => Algebra.TensorProduct.map
local notation "idU" => AlgHom.id ℂ 𝕌

/-- The enveloping coproduct is natural in the Lie algebra. -/
theorem envelopingCoproduct_natural (j : h →ₗ⁅ℂ⁆ g) :
    let J := TauCeti.UniversalEnvelopingAlgebra.map ℂ j
    (Δ).comp J = (aMap J J).comp (envelopingCoproduct (g := h)) := by
  apply EnvelopingCoaction.algHom_ext_ι
  intro x
  simp only [AlgHom.comp_apply, TauCeti.UniversalEnvelopingAlgebra.map_ι, envelopingCoproduct_ι,
    map_add, Algebra.TensorProduct.map_tmul, map_one]

theorem envelopingCoproduct_coassoc :
    ((Algebra.TensorProduct.assoc ℂ ℂ ℂ 𝕌 𝕌 𝕌).toAlgHom.comp (aMap Δ idU)).comp Δ =
      (aMap idU Δ).comp Δ := by
  apply EnvelopingCoaction.algHom_ext_ι
  intro x
  simp only [AlgHom.comp_apply, envelopingCoproduct_ι, map_add, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, map_one, Algebra.TensorProduct.one_def, TensorProduct.add_tmul,
    TensorProduct.tmul_add, AlgEquiv.toAlgHom_apply, Algebra.TensorProduct.assoc_tmul, add_assoc]

theorem envelopingCoproduct_cocomm :
    (Algebra.TensorProduct.comm ℂ 𝕌 𝕌).toAlgHom.comp Δ = Δ := by
  apply EnvelopingCoaction.algHom_ext_ι
  intro x
  simp only [AlgHom.comp_apply, envelopingCoproduct_ι, map_add, AlgEquiv.toAlgHom_apply,
    Algebra.TensorProduct.comm_tmul, add_comm]

theorem envelopingCoproduct_leftCounit :
    ((Algebra.TensorProduct.lid ℂ 𝕌).toAlgHom.comp (aMap ε idU)).comp Δ = idU := by
  apply EnvelopingCoaction.algHom_ext_ι
  intro x
  simp only [AlgHom.comp_apply, envelopingCoproduct_ι, map_add, map_one, AlgHom.id_apply,
    Algebra.TensorProduct.map_tmul, LieCochain.envelopingAugmentation_ι, AlgEquiv.toAlgHom_apply,
    Algebra.TensorProduct.lid_tmul, zero_smul, one_smul, zero_add]

theorem envelopingCoproduct_rightCounit :
    ((Algebra.TensorProduct.rid ℂ ℂ 𝕌).toAlgHom.comp (aMap idU ε)).comp Δ = idU := by
  apply EnvelopingCoaction.algHom_ext_ι
  intro x
  simp only [AlgHom.comp_apply, envelopingCoproduct_ι, map_add, map_one, AlgHom.id_apply,
    Algebra.TensorProduct.map_tmul, LieCochain.envelopingAugmentation_ι, AlgEquiv.toAlgHom_apply,
    Algebra.TensorProduct.rid_tmul, zero_smul, one_smul, add_zero]

end ClassicalFPP

