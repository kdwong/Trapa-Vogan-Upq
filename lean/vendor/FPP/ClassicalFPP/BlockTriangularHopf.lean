import ClassicalFPP.SemisimpleBlockSpecialization
import ClassicalFPP.HopfReducednessCharacteristicZero
import Mathlib.RingTheory.HopfAlgebra.Quotient

noncomputable section

set_option Elab.async false
set_option maxHeartbeats 1000000

open Matrix TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

universe u v

variable {B V : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]
  {n : ℕ} (b : Module.Basis (Fin n) ℂ V)
  {Γ : Type v} [LinearOrder Γ] (w : Fin n → Γ)

private abbrev Below := { ij : Fin n × Fin n // w ij.2 < w ij.1 }
private abbrev entry (ij : Below w) : B := coefficientMatrix (C := B) b ij.val.1 ij.val.2

/-- The equations that the coefficient matrix is block upper triangular
define a Hopf ideal, including over algebras with nilpotent elements. -/
def blockTriangularHopfIdeal : TauCeti.HopfIdeal ℂ B := by
  classical
  let J : Ideal B := Ideal.span (Set.range (entry (B := B) b w))
  have hj {i j : Fin n} (h : w j < w i) : coefficientMatrix (C := B) b i j ∈ J :=
    Ideal.subset_span ⟨⟨(i, j), h⟩, rfl⟩
  refine TauCeti.HopfIdeal.ofSpan (Set.range (entry (B := B) b w)) ?_ ?_ ?_
  · rintro _ ⟨⟨⟨i, j⟩, hij⟩, rfl⟩
    change Coalgebra.comul (R := ℂ) (coefficientMatrix (C := B) b i j) ∈
      Ideal.leftTensorIdeal ℂ B J ⊔ Ideal.rightTensorIdeal ℂ B J
    rw [comul_coefficientMatrix_eq_sum]
    refine Ideal.sum_mem _ fun k _ ↦ ?_
    by_cases hki : w k < w i
    · exact (show Ideal.leftTensorIdeal ℂ B J ≤ _ from le_sup_left)
        (Ideal.tmul_mem_leftTensorIdeal ℂ B (hj hki) _)
    · exact (show Ideal.rightTensorIdeal ℂ B J ≤ _ from le_sup_right)
        (Ideal.tmul_mem_rightTensorIdeal ℂ B _ (hj (hij.trans_le (le_of_not_gt hki))))
  · rintro _ ⟨⟨⟨i, j⟩, hij⟩, rfl⟩
    rw [show entry (B := B) b w ⟨(i, j), hij⟩ = coefficientMatrix (C := B) b i j from rfl,
      counit_coefficientMatrix b, if_neg (fun e ↦ (ne_of_lt hij) (congrArg w e).symm)]
  · rintro _ ⟨⟨⟨i, j⟩, hij⟩, rfl⟩
    let π := Ideal.Quotient.mk J
    let M := coefficientMatrix (C := B) b
    let U := M.map π
    let N := (M.map (HopfAlgebra.antipode ℂ (A := B))).map π
    have hU : U.BlockTriangular w :=
      fun _ _ h ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hj h)
    have hN : N * U = 1 := by
      have h := congrArg (fun X : Matrix (Fin n) (Fin n) B ↦ X.map π)
        (map_antipode_mul_coefficientMatrix (C := B) b)
      simpa only [Matrix.map_mul, Matrix.map_one π (map_zero π) (map_one π)] using h
    letI : Invertible U := invertibleOfLeftInverse U N hN
    have hNu : N = U⁻¹ :=
      (invOf_eq_left_inv hN).symm.trans (Matrix.invOf_eq_nonsing_inv U)
    have hi := Matrix.blockTriangular_inv_of_blockTriangular hU
    rw [← hNu] at hi
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hi hij)

theorem blockTriangularHopfIdeal_toIdeal :
    (blockTriangularHopfIdeal (B := B) b w).toIdeal = Ideal.span (Set.range (entry (B := B) b w)) := rfl

/-- A specialization of the coordinate algebra factors through the
block triangular quotient precisely when its matrix is block triangular. -/
theorem blockTriangularHopfIdeal_le_ker_iff
    {C : Type*} [CommRing C] [Algebra ℂ C] (p : B →ₐ[ℂ] C) :
    (blockTriangularHopfIdeal (B := B) b w).toIdeal ≤ RingHom.ker p.toRingHom ↔
      ((coefficientMatrix (C := B) b).map p).BlockTriangular w := by
  rw [blockTriangularHopfIdeal_toIdeal]
  constructor
  · intro h i j hij
    exact h (Ideal.subset_span ⟨⟨(i, j), hij⟩, rfl⟩)
  · intro h
    apply Ideal.span_le.mpr
    rintro _ ⟨⟨⟨i, j⟩, hij⟩, rfl⟩
    exact h hij

/-- The block diagonal part of a block triangular matrix has the same
determinant as the original matrix. -/
theorem blockDiagonalPart_det
    {C : Type*} [CommRing C] (X : Matrix (Fin n) (Fin n) C) (hX : X.BlockTriangular w) :
    (of fun i j ↦ if w i = w j then X i j else 0).det = X.det := by
  classical
  let Y : Matrix (Fin n) (Fin n) C := of fun i j ↦ if w i = w j then X i j else 0
  have hY : Y.BlockTriangular w := fun _ _ h ↦ if_neg (ne_of_gt h)
  rw [hY.det, hX.det]
  apply Finset.prod_congr rfl
  intro a _
  congr 1
  ext i j
  change (if w i = w j then X i j else 0) = X i j
  exact if_pos (i.property.trans j.property.symm)

open TauCeti.GeneralLinear

/-- The block diagonal specialization defines a section of the
coordinate restriction from the block triangular subgroup to the
centralizer subgroup. Its formula holds in the coordinate algebra itself. -/
theorem exists_blockTriangularSpecialization_section
    [Algebra.FiniteType ℂ B]
    (D : AlgebraicGroupLieAlgebra ℂ B)
    (hD : (⨆ a : ℂ, Module.End.eigenspace D.val.toLinearMap a) = ⊤)
    («λ» : Fin n → ℂ) («hλ» : ∀ j, lieAction V D (b j) = «λ» j • b j)
    (hb : Function.Surjective (coordinateBialgHom (H := B) b))
    (z : ℂ) (hz : ∀ i j, (z * «λ» i).re = (z * «λ» j).re → «λ» i = «λ» j)
    (J : TauCeti.HopfIdeal ℂ B)
    (hJ : ∀ p : B →ₐ[ℂ] ℂ, J.toIdeal ≤ RingHom.ker p.toRingHom ↔
      Commute (atPoint p inferInstance) (lieAction V D)) :
    let l := fun i ↦ (z * «λ» i).re
    let I := (blockTriangularHopfIdeal (B := B) b l).toIdeal
    ∃ (r : (B ⧸ I) →ₐ[ℂ] (B ⧸ J.toIdeal))
      (s : (B ⧸ J.toIdeal) →ₐ[ℂ] (B ⧸ I)),
      r.comp (Ideal.Quotient.mkₐ ℂ I) = Ideal.Quotient.mkₐ ℂ J.toIdeal ∧
      r.comp s = AlgHom.id ℂ (B ⧸ J.toIdeal) ∧
      ∀ i j, s (Ideal.Quotient.mk J.toIdeal (coefficientMatrix (C := B) b i j)) =
        if l i = l j then Ideal.Quotient.mk I (coefficientMatrix (C := B) b i j) else 0 := by
  classical
  let l (i : Fin n) := (z * «λ» i).re
  let I := (blockTriangularHopfIdeal (B := B) b l).toIdeal
  let R := B ⧸ I
  let S := B ⧸ J.toIdeal
  let pR := Ideal.Quotient.mkₐ ℂ I
  let pS := Ideal.Quotient.mkₐ ℂ J.toIdeal
  let M := coefficientMatrix (C := B) b
  let U := M.map pR
  let L : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ if l i = l j then U i j else 0
  have hU : U.BlockTriangular l :=
    (blockTriangularHopfIdeal_le_ker_iff b l pR).mp
      (fun _ h ↦ Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have hdet : IsUnit L.det := by
    rw [blockDiagonalPart_det l U hU]
    have hmap : pR M.det = (M.map pR).det := pR.map_det M
    exact hmap ▸ (isUnit_det_coefficientMatrix (C := B) b).map pR
  let f := (coordinateBialgHom (H := B) b).toAlgHom
  let g := (generalLinearToPoint (R := ℂ) n (Matrix.GeneralLinearGroup.mk'' L hdet)).ofConv
  let x (i j : Fin n) := coordinateHopfAlgebraAlgEquiv ℂ n
    (coordinateRingMap ℂ n (MvPolynomial.X (i, j)))
  have hf (i j : Fin n) : f (x i j) = M i j := coordinateBialgHom_X b i j
  have hg (i j : Fin n) : g (x i j) = L i j := generalLinearToPoint_apply (R := ℂ) n _ i j
  letI : IsReduced R := isReduced_hopf_overComplex
  letI : IsReduced S := isReduced_hopf_overComplex
  have hR := algebraicPointsSeparate_of_reduced_finiteType R
  have hS := algebraicPointsSeparate_of_reduced_finiteType S
  have hpoint (p : R →ₐ[ℂ] ℂ) :
      ∃ q : B →ₐ[ℂ] ℂ, J.toIdeal ≤ RingHom.ker q.toRingHom ∧ q.comp f = p.comp g := by
    let p' := p.comp pR
    have htri : (pointMatrix b p').BlockTriangular l := by
      intro i j hij
      change p (U i j) = 0
      rw [hU hij, map_zero]
    obtain ⟨q, ⟨hq, hblocks⟩, _⟩ := existsUnique_point_semisimpleSpecialization
      D hD b «λ» «hλ» hb z hz p' htri
    refine ⟨q, (hJ q).mpr hq, ?_⟩
    apply coordinateHopfAlgebra_algHom_ext ℂ n
    intro i j
    change q (f (x i j)) = p (g (x i j))
    rw [hf, hg]
    by_cases h : l i = l j
    · have h' : «λ» i = «λ» j := hz i j h
      change pointMatrix b q i j = p (if l i = l j then U i j else 0)
      rw [if_pos h]
      exact hblocks i j h'
    · have h' : «λ» i ≠ «λ» j := fun e ↦ h (by simp only [l, e])
      change pointMatrix b q i j = p (if l i = l j then U i j else 0)
      rw [if_neg h, map_zero]
      exact (point_commutes_with_tangent_iff_blockDiagonal D b «λ» «hλ» q).mp hq i j h'
  have hker : RingHom.ker f.toRingHom ≤ RingHom.ker g.toRingHom := by
    intro a ha
    change g a = 0
    apply hR
    intro p
    obtain ⟨q, _, hq⟩ := hpoint p
    have hfa : f a = 0 := ha
    calc
      _ = q (f a) := (AlgHom.congr_fun hq a).symm
      _ = p 0 := by rw [hfa, map_zero, map_zero]
  let ρ := f.liftOfSurjective hb g hker
  have hρ (x : coordinateHopfAlgebra ℂ n) : ρ (f x) = g x :=
    DFunLike.congr_fun (AlgHom.liftOfSurjective_comp f hb g hker) x
  have hρJ : J.toIdeal ≤ RingHom.ker ρ.toRingHom := by
    intro a ha
    change ρ a = 0
    apply hR
    intro p
    obtain ⟨q, hqJ, hq⟩ := hpoint p
    obtain ⟨x, rfl⟩ := hb a
    change p (ρ (f x)) = _
    rw [hρ]
    have hq₀ : q (f x) = 0 := hqJ ha
    exact (AlgHom.congr_fun hq x).symm.trans (hq₀.trans (map_zero p).symm)
  let s := Ideal.Quotient.liftₐ J.toIdeal ρ hρJ
  have hI : I ≤ RingHom.ker pS.toRingHom := by
    apply (blockTriangularHopfIdeal_le_ker_iff b l pS).mpr
    intro i j hij
    apply hS
    intro p
    have hcomm := (hJ (p.comp pS)).mp (fun x ha ↦ by
      change p (pS x) = 0
      have hx : pS x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
      rw [hx, map_zero])
    change (p.comp pS) (M i j) = p 0
    rw [map_zero]
    exact (point_commutes_with_tangent_iff_blockDiagonal D b «λ» «hλ» (p.comp pS)).mp
      hcomm i j (fun e ↦ (ne_of_lt hij) (by simp only [l, e]))
  let r := Ideal.Quotient.liftₐ I pS hI
  have hs (i j : Fin n) : s (pS (M i j)) = L i j := by
    change ρ (M i j) = _
    rw [← hf, hρ, hg]
  refine ⟨r, s, rfl, ?_, hs⟩
  have he : r.comp ρ = pS := by
    have he' : (r.comp ρ).comp f = pS.comp f := by
      apply coordinateHopfAlgebra_algHom_ext ℂ n
      intro i j
      change r (ρ (f (x i j))) = pS (f (x i j))
      rw [hρ, hg, hf]
      by_cases h : l i = l j
      · change r (if l i = l j then U i j else 0) = _
        rw [if_pos h]
        rfl
      · change r (if l i = l j then U i j else 0) = _
        rw [if_neg h, map_zero]
        symm
        apply hS
        intro p
        have hcomm := (hJ (p.comp pS)).mp (fun x ha ↦ by
          change p (pS x) = 0
          have hx : pS x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
          rw [hx, map_zero])
        change (p.comp pS) (M i j) = p 0
        rw [map_zero]
        exact (point_commutes_with_tangent_iff_blockDiagonal D b «λ» «hλ» (p.comp pS)).mp
          hcomm i j (fun e ↦ h (by simp only [l, e]))
    ext y
    obtain ⟨a, rfl⟩ := hb y
    exact AlgHom.congr_fun he' a
  ext y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact AlgHom.congr_fun he a

end ClassicalFPP.RationalComodule
