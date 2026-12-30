import ClassicalFPP.SectionTenIntegral
import ClassicalFPP.ProductCoordinateBialgebra

/-! The invariant integral on the product of two reductive affine groups. -/
noncomputable section
open WithConv Langlands.RealCoveringGroups
open scoped Classical TensorProduct RingTheory.LinearMap
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open RationalComodule SectionTen

variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]

def leftCoordinate (A B : Type) [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] : A →ₐc[ℂ] A ⊗[ℂ] B :=
  (Bialgebra.TensorProduct.map (R := ℂ) (S := ℂ) (BialgHom.id ℂ A)
    (Bialgebra.unitBialgHom ℂ B)).comp (Bialgebra.TensorProduct.rid ℂ ℂ A).symm.toBialgHom

def rightCoordinate (A B : Type) [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] : B →ₐc[ℂ] A ⊗[ℂ] B :=
  (Bialgebra.TensorProduct.map (R := ℂ) (S := ℂ) (Bialgebra.unitBialgHom ℂ A)
    (BialgHom.id ℂ B)).comp (Bialgebra.TensorProduct.lid ℂ B).symm.toBialgHom

theorem coordinate_mul (a : A) (b : B) :
    leftCoordinate A B a * rightCoordinate A B b = a ⊗ₜ[ℂ] b := by
  change (a ⊗ₜ[ℂ] Bialgebra.unitBialgHom ℂ B 1) *
    (Bialgebra.unitBialgHom ℂ A 1 ⊗ₜ[ℂ] b) = _
  rw [map_one,map_one,Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

theorem restrict_mul_point (f : A →ₐc[ℂ] B) (p q : Points B) (a : A) :
    (p*q).ofConv (f a) =
      (toConv (p.ofConv.comp f.toAlgHom) * toConv (q.ofConv.comp f.toAlgHom)).ofConv a :=
  DFunLike.congr_fun (AlgHom.convMul_comp_bialgHom_distrib p q f) a

theorem leftTranslate_tensor (h : AlgebraicPointsSeparate (A ⊗[ℂ] B))
    (p : Points (A ⊗[ℂ] B)) (a : A) (b : B) :
    leftTranslate p (a ⊗ₜ[ℂ] b) =
      leftTranslate (toConv (p.ofConv.comp (leftCoordinate A B).toAlgHom)) a ⊗ₜ[ℂ]
      leftTranslate (toConv (p.ofConv.comp (rightCoordinate A B).toAlgHom)) b := by
  apply h
  intro q
  let r : Points (A ⊗[ℂ] B) := toConv q
  change r.ofConv (leftTranslate p _) = r.ofConv _
  rw [leftTranslate_eval,← coordinate_mul,← coordinate_mul,map_mul,map_mul,
    restrict_mul_point,restrict_mul_point]
  exact congrArg₂ (· * ·)
    (leftTranslate_eval _ (toConv (r.ofConv.comp (leftCoordinate A B).toAlgHom)) a).symm
    (leftTranslate_eval _ (toConv (r.ofConv.comp (rightCoordinate A B).toAlgHom)) b).symm

/-- Integrate a regular function over the two factors successively. -/
theorem tensor_reductive (hA : AlgebraicPointsSeparate A) (hB : AlgebraicPointsSeparate B)
    (h : AlgebraicPointsSeparate (A ⊗[ℂ] B))
    (ha : IsLinearlyReductive.{0} A) (hb : IsLinearlyReductive.{0} B) :
    IsLinearlyReductive.{0} (A ⊗[ℂ] B) := by
  obtain ⟨x,hx,hx'⟩ := (reductive_iff_integral hA).mp ha
  obtain ⟨y,hy,hy'⟩ := (reductive_iff_integral hB).mp hb
  let I := (TensorProduct.lid ℂ ℂ).toLinearMap.comp (TensorProduct.map x y)
  have hI (a : A) (b : B) : I (a ⊗ₜ[ℂ] b) = x a * y b := rfl
  apply (reductive_iff_integral h).mpr
  refine ⟨I,?_,?_⟩
  · rw [Algebra.TensorProduct.one_def,hI,hx,hy,one_mul]
  intro p t
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add]
  | tmul a b => rw [leftTranslate_tensor h,hI,hI,hx',hy']

end ClassicalFPP.ABPTV
