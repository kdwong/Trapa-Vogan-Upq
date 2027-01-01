import Upq.Aq.ProductSubquotient
import Upq.Aq.OperatorLength
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.PiTensorProductIrreducibility

/-! # The matrix units on a product of Levi factors -/

noncomputable section
open ClassicalFPP CategoryTheory Function Langlands.RealCoveringGroups
open scoped Classical TensorProduct
namespace Upq.Aq.Blocks.Factors
open Representations
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} {P : Parabolic G I}
  {W Z : Representations.{0} P.pair} {F : Factors P} {T Y : F.Modules}

abbrev Units (F : Factors P) := Σ i, F.Site i

def generators (F : Factors P) (Z : Representations.{0} P.pair) (a : F.Units) :=
  F.large Z a.1 a.2

def tensorUnits (F : Factors P) (Y : F.Modules) (a : F.Units) : Module.End ℂ (F.Tensor Y) :=
  piTensorFactorAlgHom (V := fun i ↦ (Y i).V) a.1 (F.small Y a.1 a.2)

theorem generator_map (f : Z ⟶ W) :
    Operators.Hom (F.generators Z) (F.generators W) (linearMap f) :=
  fun _ x ↦ (morphism_intertwines f).1 _ x

theorem tensor_unit (v : F.Vectors Y) (i) (a : F.Site i) :
    F.tensorUnits Y ⟨i,a⟩ (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (update v i (F.small Y i a (v i))) := by
  rw [tensorUnits,piTensorFactorAlgHom_apply,PiTensorProduct.map_tprod]
  congr 1
  funext j
  by_cases hj : j = i
  · subst j; simp
  rw [Pi.mulSingle_eq_of_ne hj,update_of_ne hj]
  rfl

theorem tensor_hom (f : ∀ i, T i ⟶ Y i) :
    Operators.Hom (F.tensorUnits T) (F.tensorUnits Y) (tensorMap (F := F) f) := by
  rintro ⟨i,a⟩ x
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add,hx,hy]
  | smul_tprod c v =>
    simp only [map_smul,tensor_unit,tensorMap,PiTensorProduct.map_tprod]
    rw [← (morphism_intertwines (f i)).1 (F.K i |>.coords.generatorUnit a.1 a.2)]
    exact congrArg (fun t ↦ c • PiTensorProduct.tprod ℂ t)
      (funext (apply_update (fun j ↦ ⇑(linearMap (f j))) v i _))

theorem Product.finite (hw : F.Product Y W) (h : Operators.FiniteLength (F.tensorUnits Y)) :
    Operators.FiniteLength (F.generators W) := by
  obtain ⟨e,he⟩ := hw
  refine h.push (f := e.toLinearMap) ?_ e.surjective
  rintro ⟨i,a⟩ x
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => simp only [map_add,hx,hy]
  | smul_tprod c v =>
    simp only [map_smul,tensor_unit,LinearEquiv.coe_coe]
    exact congrArg (c • ·) (he i v a)

end Upq.Aq.Blocks.Factors
end
