import ClassicalFPP.RationalStabilizerIdeal
import ClassicalFPP.MatrixCentralizerHopfIdeal
import ClassicalFPP.RationalPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory TauCeti TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP

universe u v w
variable {A : Type u} {V : Type v} [CommRing A] [HopfAlgebra ℂ A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (c : TauCeti.Comodule ℂ A V) (v : V)

/-- The coefficient of the difference between the orbit vector and the fixed vector. -/
def stabilizerCoefficient (f : Module.Dual ℂ V) : A :=
  letI := c
  matrixCoefficient f v - algebraMap ℂ A (f v)

private theorem stabilizerCoefficient_eq (f : Module.Dual ℂ V) :
    stabilizerCoefficient c v f =
      TensorProduct.lid ℂ A (f.rTensor A (c.coact v - v ⊗ₜ[ℂ] (1 : A))) := by
  letI := c
  simp only [stabilizerCoefficient, matrixCoefficient_def, map_sub, LinearMap.rTensor_def,
    TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
    Algebra.algebraMap_eq_smul_one]

/-- The coefficient equations for fixing a vector in a finite rational
representation define a Hopf ideal. -/
def rationalStabilizerHopfIdeal : HopfIdeal ℂ A := by
  classical
  letI := c
  let b := Module.finBasis ℂ V
  let a (f : Module.Dual ℂ V) (w : V) : A := matrixCoefficient f w
  let d := stabilizerCoefficient c v
  let J := Ideal.span (Set.range d)
  have hmem (f : Module.Dual ℂ V) : d f ∈ J := Ideal.subset_span ⟨f, rfl⟩
  have hsum (f : Module.Dual ℂ V) :
      ∑ i, (b.coord i v) • a f (b i) = a f v := by
    have h := congrArg (matrixCoefficientLinear (R := ℂ) (C := A) f) (b.sum_repr v)
    simpa only [map_sum, map_smul, matrixCoefficientLinear_apply, Module.Basis.coord_apply, a] using h
  have hscalar (f : Module.Dual ℂ V) :
      Coalgebra.comul (R := ℂ) (algebraMap ℂ A (f v)) =
        algebraMap ℂ A (f v) ⊗ₜ[ℂ] (1 : A) := by
    change (Bialgebra.comulAlgHom ℂ A) (algebraMap ℂ A (f v)) =
      (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] A) (algebraMap ℂ A (f v))
    rw [AlgHom.commutes, AlgHom.commutes]
  refine HopfIdeal.ofSpan (Set.range d) ?_ ?_ ?_
  · rintro _ ⟨f, rfl⟩
    have hs :
        ∑ i, a f (b i) ⊗ₜ[ℂ] algebraMap ℂ A (b.coord i v) =
          a f v ⊗ₜ[ℂ] (1 : A) := by
      calc
        _ = ∑ i, (b.coord i v • a f (b i)) ⊗ₜ[ℂ] (1 : A) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        _ = _ := by rw [← TensorProduct.sum_tmul, hsum f]
    have hΔ : Coalgebra.comul (R := ℂ) (d f) =
        (∑ i, a f (b i) ⊗ₜ[ℂ] d (b.coord i)) + d f ⊗ₜ[ℂ] (1 : A) := by
      change Coalgebra.comul (R := ℂ) (a f v - algebraMap ℂ A (f v)) = _
      rw [map_sub, hscalar,
        show Coalgebra.comul (R := ℂ) (a f v) =
          ∑ i, a f (b i) ⊗ₜ[ℂ] a (b.coord i) v from
            comul_matrixCoefficient_eq_sum (C := A) b f v]
      change (∑ i, a f (b i) ⊗ₜ[ℂ] a (b.coord i) v) -
          algebraMap ℂ A (f v) ⊗ₜ[ℂ] (1 : A) =
        (∑ i, a f (b i) ⊗ₜ[ℂ] (a (b.coord i) v - algebraMap ℂ A (b.coord i v))) +
          (a f v - algebraMap ℂ A (f v)) ⊗ₜ[ℂ] (1 : A)
      rw [TensorProduct.sub_tmul]
      simp only [TensorProduct.tmul_sub, Finset.sum_sub_distrib, hs]
      abel
    rw [hΔ]
    exact add_mem
      ((show Ideal.rightTensorIdeal ℂ A J ≤ _ from le_sup_right)
        (Ideal.sum_mem _ fun i _ ↦ Ideal.tmul_mem_rightTensorIdeal ℂ A (a f (b i)) (hmem (b.coord i))))
      ((show Ideal.leftTensorIdeal ℂ A J ≤ _ from le_sup_left)
        (Ideal.tmul_mem_leftTensorIdeal ℂ A (hmem f) (1 : A)))
  · rintro _ ⟨f, rfl⟩
    change Coalgebra.counit (R := ℂ) (a f v - algebraMap ℂ A (f v)) = 0
    rw [map_sub, show Coalgebra.counit (R := ℂ) (a f v) = f v from
      counit_matrixCoefficient f v]
    change f v - (Bialgebra.counitAlgHom ℂ A) (algebraMap ℂ A (f v)) = 0
    rw [AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
  · rintro _ ⟨f, rfl⟩
    let S := HopfAlgebra.antipode ℂ (A := A)
    let r : Coalgebra.Repr ℂ (a f v) (Fin (Module.finrank ℂ V)) :=
      { index := Finset.univ
        left i := a f (b i)
        right i := a (b.coord i) v
        eq := (comul_matrixCoefficient_eq_sum (C := A) b f v).symm }
    have hc : ∑ i, S (a f (b i)) * a (b.coord i) v = algebraMap ℂ A (f v) := by
      simpa only [r, S, a, counit_matrixCoefficient] using
        HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit r
    have hs : ∑ i, S (a f (b i)) * algebraMap ℂ A (b.coord i v) = S (a f v) := by
      calc
        _ = ∑ i, S ((b.coord i v) • a f (b i)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smul, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
        _ = _ := by rw [← map_sum, hsum f]
    have he : S (d f) = -(∑ i, S (a f (b i)) * d (b.coord i)) := by
      change S (a f v - algebraMap ℂ A (f v)) = _
      have hS : S (algebraMap ℂ A (f v)) = algebraMap ℂ A (f v) :=
        (HopfAlgebra.antipodeAlgHom (R := ℂ) (A := A)).commutes (f v)
      rw [map_sub, hS]
      change S (a f v) - algebraMap ℂ A (f v) =
        -(∑ i, S (a f (b i)) * (a (b.coord i) v - algebraMap ℂ A (b.coord i v)))
      rw [show (∑ i, S (a f (b i)) * (a (b.coord i) v - algebraMap ℂ A (b.coord i v))) =
          algebraMap ℂ A (f v) - S (a f v) by
        simp only [mul_sub, Finset.sum_sub_distrib, hc, hs], neg_sub]
    change S (d f) ∈ J
    rw [he]
    exact J.neg_mem (J.sum_mem fun i _ ↦ J.mul_mem_left _ (hmem (b.coord i)))

theorem rationalStabilizerHopfIdeal_toIdeal :
    (rationalStabilizerHopfIdeal c v).toIdeal = rationalStabilizerIdeal c.coact v := by
  change Ideal.span (Set.range (stabilizerCoefficient c v)) = _
  exact congrArg (fun f : Module.Dual ℂ V → A ↦ Ideal.span (Set.range f))
    (funext (stabilizerCoefficient_eq c v))

theorem rationalStabilizerIdeal_eq_span_coefficients :
    rationalStabilizerIdeal c.coact v = Ideal.span (Set.range (stabilizerCoefficient c v)) :=
  (rationalStabilizerHopfIdeal_toIdeal c v).symm

theorem stabilizerCoefficient_map
    {B : Type w} [CommRing B] [HopfAlgebra ℂ B]
    (i : A →ₐc[ℂ] B) (c' : TauCeti.Comodule ℂ B V)
    (h : ∀ w, TensorProduct.map LinearMap.id i.toAlgHom.toLinearMap (c.coact w) =
      c'.coact w)
    (φ : Module.Dual ℂ V) :
    i (stabilizerCoefficient c v φ) = stabilizerCoefficient c' v φ := by
  rw [stabilizerCoefficient_eq, stabilizerCoefficient_eq]
  have hmap (t : V ⊗[ℂ] A) :
      i (TensorProduct.lid ℂ A (φ.rTensor A t)) =
        TensorProduct.lid ℂ B
          (φ.rTensor B (TensorProduct.map LinearMap.id i.toAlgHom.toLinearMap t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul w a =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        TensorProduct.lid_tmul, AlgHom.toLinearMap_apply, map_smul]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [hmap, map_sub, h, TensorProduct.map_tmul, LinearMap.id_apply,
    AlgHom.toLinearMap_apply, map_one]

/-- The coordinate Hopf algebra of the stabilizer of the specified vector. -/
abbrev rationalStabilizerCoordinate : CommHopfAlgCat ℂ :=
  CommHopfAlgCat.quotient (CommHopfAlgCat.of ℂ A) (rationalStabilizerHopfIdeal c v)

/-- Restrict functions to the stabilizer of the specified vector. -/
def rationalStabilizerRestriction : A →ₐc[ℂ] rationalStabilizerCoordinate c v :=
  (CommHopfAlgCat.mkQuotient (CommHopfAlgCat.of ℂ A) (rationalStabilizerHopfIdeal c v)).hom

theorem rationalStabilizerRestriction_surjective :
    Function.Surjective (rationalStabilizerRestriction c v) :=
  CommHopfAlgCat.mkQuotient_surjective (CommHopfAlgCat.of ℂ A) (rationalStabilizerHopfIdeal c v)

theorem rationalStabilizerRestriction_kernel :
    RingHom.ker (rationalStabilizerRestriction c v).toAlgHom.toRingHom =
      rationalStabilizerIdeal c.coact v :=
  (CommHopfAlgCat.mkQuotient_ker (CommHopfAlgCat.of ℂ A) (rationalStabilizerHopfIdeal c v)).trans
    (rationalStabilizerHopfIdeal_toIdeal c v)

theorem rationalStabilizerRestriction_fixes :
    TensorProduct.map LinearMap.id (rationalStabilizerRestriction c v).toAlgHom.toLinearMap
      (c.coact v) = v ⊗ₜ[ℂ] (1 : rationalStabilizerCoordinate c v) :=
  (rationalStabilizerIdeal_le_ker_iff c.coact v (rationalStabilizerRestriction c v).toAlgHom).mp
    (rationalStabilizerRestriction_kernel c v).symm.le

/-- The complex points annihilating the stabilizer ideal are exactly the
points fixing the vector in the original rational representation. -/
theorem rationalStabilizerIdeal_le_ker_iff_atPoint (p : A →ₐ[ℂ] ℂ) :
    rationalStabilizerIdeal c.coact v ≤ RingHom.ker p.toRingHom ↔
      RationalComodule.atPoint p c v = v := by
  rw [rationalStabilizerIdeal_le_ker_iff]
  have he (z : V ⊗[ℂ] A) :
      TensorProduct.rid ℂ V (TensorProduct.map LinearMap.id p.toLinearMap z) =
        LinearMap.tensorComponent p.toLinearMap z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul w a => simp [LinearMap.tensorComponent_tmul]
    | add z w hz hw => simp only [map_add, hz, hw]
  have hr : TensorProduct.rid ℂ V (v ⊗ₜ[ℂ] (1 : ℂ)) = v := by simp
  rw [← (TensorProduct.rid ℂ V).injective.eq_iff, he, hr]
  rfl

end ClassicalFPP
