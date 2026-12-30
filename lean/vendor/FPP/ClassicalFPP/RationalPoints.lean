import ClassicalFPP.EnvelopingCoaction
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix
import Mathlib.Algebra.Lie.Killing

noncomputable section

open scoped TensorProduct
open TauCeti.Comodule

namespace ClassicalFPP.RationalComodule

attribute [local instance 100] LieRing.ofAssociativeRing

section Evaluation

variable {B V W : Type*} [CommRing B] [Bialgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Action of a point of an affine group on a right comodule. -/
abbrev atPoint (p : B →ₐ[ℂ] ℂ) (c : TauCeti.Comodule ℂ B V) : V →ₗ[ℂ] V :=
  letI := c
  coactComponent p.toLinearMap

theorem atPoint_natural (p : B →ₐ[ℂ] ℂ) {c : TauCeti.Comodule ℂ B V}
    {d : TauCeti.Comodule ℂ B W} (f : V →ₗ[ℂ] W)
    (h : f.rTensor B ∘ₗ c.coact = d.coact ∘ₗ f) (v : V) :
    atPoint p d (f v) = f (atPoint p c v) := by
  change LinearMap.tensorComponent p.toLinearMap (d.coact (f v)) = _
  rw [← show f.rTensor B (c.coact v) = d.coact (f v) from LinearMap.congr_fun h v]
  exact LinearMap.tensorComponent_map p.toLinearMap f LinearMap.id (c.coact v)

private theorem atPoint_combine (p : B →ₐ[ℂ] ℂ) (x : V ⊗[ℂ] B) (y : W ⊗[ℂ] B) :
    LinearMap.tensorComponent p.toLinearMap (tensorCombine (x ⊗ₜ[ℂ] y)) =
      LinearMap.tensorComponent p.toLinearMap x ⊗ₜ[ℂ] LinearMap.tensorComponent p.toLinearMap y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [TensorProduct.add_tmul, map_add, hx, hz]
  | tmul v b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
    | tmul w c =>
      simp only [tensorCombine_tmul_tmul, LinearMap.tensorComponent_tmul,
        TensorProduct.smul_tmul_smul, AlgHom.toLinearMap_apply, map_mul]

theorem atPoint_tensor (p : B →ₐ[ℂ] ℂ) (c : TauCeti.Comodule ℂ B V)
    (d : TauCeti.Comodule ℂ B W) (v : V) (w : W) :
    letI := c
    letI := d
    atPoint p (tensor ℂ B V W) (v ⊗ₜ[ℂ] w) =
      atPoint p c v ⊗ₜ[ℂ] atPoint p d w := by
  let _ := c
  let _ := d
  simp only [atPoint, coactComponent_apply, tensor_coact, tensorCoact_tmul, atPoint_combine]

theorem det_atPoint [FiniteDimensional ℂ V] (p : B →ₐ[ℂ] ℂ) (c : TauCeti.Comodule ℂ B V) :
    (atPoint p c).det =
      letI := c
      p (coefficientMatrix (C := B) (Module.finBasis ℂ V)).det := by
  let _ := c
  let b := Module.finBasis ℂ V
  rw [← LinearMap.det_toMatrix b, p.map_det]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply]
  change b.repr (atPoint p c (b j)) i = p ((coefficientMatrix (C := B) b) i j)
  rw [coefficientMatrix_apply, matrixCoefficient_def]
  change b.repr (LinearMap.tensorComponent p.toLinearMap (c.coact (b j))) i =
    p (TensorProduct.lid ℂ B (TensorProduct.map (b.coord i) LinearMap.id (c.coact (b j))))
  generalize c.coact (b j) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu => simp only [map_add, Finsupp.add_apply, ht, hu]
  | tmul v a =>
    simp [Finsupp.smul_apply, smul_eq_mul, mul_comm (p a)]

end Evaluation

section Adjoint

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] (p : B →ₐ[ℂ] ℂ) (c : TauCeti.Comodule ℂ B g)
  (hc : EnvelopingCoaction.PreservesBracket c)

omit [FiniteDimensional ℂ g] in
include hc in
/-- Evaluation of a bracket-preserving coaction preserves the Lie bracket. -/
theorem atPoint_lie (x y : g) :
    atPoint p c ⁅x, y⁆ = ⁅atPoint p c x, atPoint p c y⁆ := by
  let A := TensorProduct.lift (LieAlgebra.ad ℂ g).toLinearMap
  change LinearMap.tensorComponent p.toLinearMap (c.coact ⁅x, y⁆) = _
  rw [hc, show A.rTensor B = TensorProduct.map A LinearMap.id from rfl,
    LinearMap.tensorComponent_map, LinearMap.comp_id, atPoint_combine]
  rfl

include p c hc in
/-- Evaluation at a point gives a Lie algebra automorphism for an adjoint coaction. -/
def atPointLieEquiv : g ≃ₗ⁅ℂ⁆ g := by
  letI := c
  let E := LinearMap.equivOfIsUnitDet (f := atPoint p c) (by
    rw [det_atPoint p c]
    exact (isUnit_det_coefficientMatrix (C := B) (Module.finBasis ℂ g)).map p)
  refine { E with
    map_lie' := fun {x y} ↦ ?_ }
  change E ⁅x, y⁆ = ⁅E x, E y⁆
  simp only [E, LinearMap.equivOfIsUnitDet_apply, atPoint_lie p c hc]

include hc in
@[simp] theorem atPointLieEquiv_apply (x : g) : atPointLieEquiv p c hc x = atPoint p c x := by
  change LinearMap.equivOfIsUnitDet _ x = _
  exact LinearMap.equivOfIsUnitDet_apply _ x

end Adjoint
end ClassicalFPP.RationalComodule

