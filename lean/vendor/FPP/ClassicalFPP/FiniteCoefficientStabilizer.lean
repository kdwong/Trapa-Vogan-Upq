import ClassicalFPP.FiniteCoefficientHopf
import ClassicalFPP.RationalVectorStabilizerHopf
import Mathlib.RingTheory.Ideal.Operations

noncomputable section

open TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

universe u v

variable {A V : Type u} {B : Type v} [CommRing A] [HopfAlgebra ℂ A]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]

/-- A rational coaction descends along an injective coordinate morphism
when the coefficients of a basis belong to its image. -/
theorem exists_comodule_of_coefficientMatrix_mem_range
    (i : B →ₐc[ℂ] A) (hi : Function.Injective i)
    (c : TauCeti.Comodule ℂ A V) {n : ℕ} (b : Module.Basis (Fin n) ℂ V)
    (hcoeff : letI := c
      ∀ p q, coefficientMatrix (C := A) b p q ∈ i.toAlgHom.range) :
    ∃ d : TauCeti.Comodule ℂ B V,
      ∀ v, TensorProduct.map LinearMap.id i.toAlgHom.toLinearMap (d.coact v) = c.coact v := by
  classical
  letI := c
  choose a ha using hcoeff
  have hentry (p q : Fin n) : i (a p q) = coefficientMatrix (C := A) b p q := ha p q
  let d : V →ₗ[ℂ] V ⊗[ℂ] B := b.constr ℂ (fun j ↦ ∑ k, b k ⊗ₜ[ℂ] a k j)
  have hd (j : Fin n) : d (b j) = ∑ k, b k ⊗ₜ[ℂ] a k j :=
    b.constr_basis ℂ (fun j ↦ ∑ k, b k ⊗ₜ[ℂ] a k j) j
  have hcom (p q : Fin n) :
      Coalgebra.comul (R := ℂ) (a p q) = ∑ k, a p k ⊗ₜ[ℂ] a k q := by
    apply TensorProduct.map_injective_of_flat_flat i.toCoalgHom.toLinearMap
      i.toCoalgHom.toLinearMap hi hi
    have hmap : TensorProduct.map i.toLinearMap i.toLinearMap
          (Coalgebra.comul (R := ℂ) (a p q)) = Coalgebra.comul (R := ℂ) (i (a p q)) :=
      CoalgHomClass.map_comp_comul_apply i.toCoalgHom (a p q)
    change TensorProduct.map i.toLinearMap i.toLinearMap
      (Coalgebra.comul (R := ℂ) (a p q)) = _
    calc
      _ = Coalgebra.comul (R := ℂ) (i (a p q)) := hmap
      _ = ∑ k, coefficientMatrix (C := A) b p k ⊗ₜ[ℂ] coefficientMatrix (C := A) b k q :=
        (congrArg (Coalgebra.comul (R := ℂ)) (hentry p q)).trans
          (comul_coefficientMatrix_eq_sum b p q)
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [TensorProduct.map_tmul]
        exact congrArg₂ (fun x y : A ↦ x ⊗ₜ[ℂ] y) (hentry p k).symm (hentry k q).symm
  have hε (p q : Fin n) :
      Coalgebra.counit (R := ℂ) (a p q) = if p = q then 1 else 0 := by
    calc
      _ = Coalgebra.counit (R := ℂ) (i (a p q)) :=
        (CoalgHomClass.counit_comp_apply i (a p q)).symm
      _ = _ := (congrArg (Coalgebra.counit (R := ℂ)) (hentry p q)).trans
        (counit_coefficientMatrix b p q)
  let D : TauCeti.Comodule ℂ B V :=
    { coact := d
      coassoc := by
        apply b.ext
        intro j
        change TensorProduct.assoc ℂ V B B (d.rTensor B (d (b j))) =
          (Coalgebra.comul (R := ℂ)).lTensor V (d (b j))
        rw [hd j]
        simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, hd,
          TensorProduct.sum_tmul, TensorProduct.assoc_tmul, TensorProduct.tmul_sum, hcom]
        exact Finset.sum_comm
      lTensor_counit_comp_coact := by
        apply b.ext
        intro j
        change (Coalgebra.counit (R := ℂ)).lTensor V (d (b j)) = b j ⊗ₜ[ℂ] (1 : ℂ)
        rw [hd j]
        simp only [map_sum, LinearMap.lTensor_tmul, hε, TensorProduct.tmul_ite,
          TensorProduct.tmul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] }
  refine ⟨D, fun v ↦ ?_⟩
  have he : (TensorProduct.map LinearMap.id i.toAlgHom.toLinearMap).comp d = c.coact := by
    apply b.ext
    intro j
    change TensorProduct.map LinearMap.id i.toAlgHom.toLinearMap (d (b j)) = c.coact (b j)
    rw [hd, coact_basis_eq_sum_coefficientMatrix b j]
    simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply]
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (fun z : A ↦ b k ⊗ₜ[ℂ] z)
      (show i.toAlgHom (a k j) = _ from hentry k j)
  exact LinearMap.congr_fun he v

end ClassicalFPP.RationalComodule

namespace ClassicalFPP

open RationalComodule

universe u

variable {A V : Type u} [CommRing A] [HopfAlgebra ℂ A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

set_option maxHeartbeats 1100000 in
/-- Connectedness of the actual stabilizer follows from connectedness
on finite coefficient algebras carrying the original coaction.
Both an idempotent representative and the coefficients of its
idempotent relation lie in a single finite coefficient algebra. -/
theorem rationalStabilizer_connected_of_finiteCoefficients
    (c : TauCeti.Comodule ℂ A V) (v : V)
    (hconn : ∀ a : A, a * a = a → a = 0 ∨ a = 1)
    (hfinite : ∀ (B : Type) [CommRing B] [HopfAlgebra ℂ B] [Algebra.FiniteType ℂ B]
      (i : B →ₐc[ℂ] A), Function.Injective i →
      (∀ x : B, x * x = x → x = 0 ∨ x = 1) →
      ∀ d : TauCeti.Comodule ℂ B V,
        (∀ w, TensorProduct.map LinearMap.id i.toAlgHom.toLinearMap (d.coact w) = c.coact w) →
        ∀ f : rationalStabilizerCoordinate d v, f * f = f → f = 0 ∨ f = 1) :
    ∀ e : rationalStabilizerCoordinate c v, e * e = e → e = 0 ∨ e = 1 := by
  classical
  letI := c
  intro e he
  let r := rationalStabilizerRestriction c v
  obtain ⟨x, rfl⟩ := rationalStabilizerRestriction_surjective c v e
  have hx : x * x - x ∈ rationalStabilizerIdeal c.coact v := by
    rw [← rationalStabilizerRestriction_kernel c v]
    change r (x * x - x) = 0
    rw [map_sub, map_mul, he, sub_self]
  rw [rationalStabilizerIdeal_eq_span_coefficients c v] at hx
  obtain ⟨a, ha⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hx
  let b := Module.finBasis ℂ V
  let S : Set A := {x} ∪
    Set.range (fun j : Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V) ↦
      coefficientMatrix (C := A) b j.1 j.2) ∪
    a '' (a.support : Set (Module.Dual ℂ V))
  have hS : S.Finite :=
    ((Set.finite_singleton x).union (Set.finite_range _)).union (a.support.finite_toSet.image _)
  obtain ⟨D, hD, hSD⟩ :=
    TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_of_setFinite
      (k := ℂ) (C := A) S hS
  letI : Module.Finite ℂ D.toSubmodule := hD
  let N := D.toRegularSubcomodule
  letI : Module.Finite ℂ N := D.toRegularSubcomodule_finite
  let bN := Module.finBasis ℂ N
  let B := coefficientHopfAlgebra (B := A) bN
  let i := coefficientHopfInclusion (B := A) bN
  have hi : Function.Injective i := coefficientHopfInclusion_injective bN
  have hmem (z : A) (hz : z ∈ S) : z ∈ i.toAlgHom.range := by
    have hh := matrixCoefficient_mem_range_coefficientHopfInclusion (B := A) bN
      ((Coalgebra.counit (R := ℂ) (A := A)).comp (SMulMemClass.subtype N))
      (⟨z, hSD hz⟩ : N)
    rw [matrixCoefficient_counit_comp_subtype N] at hh
    exact hh
  obtain ⟨d, hd⟩ := exists_comodule_of_coefficientMatrix_mem_range i hi c b
    (fun p q ↦ hmem _ (Or.inl (Or.inr ⟨(p, q), rfl⟩)))
  obtain ⟨y, hy⟩ := hmem x (Or.inl (Or.inl rfl))
  have ha' (φ : Module.Dual ℂ V) (hφ : φ ∈ a.support) :
      ∃ z : B, i z = a φ := hmem _ (Or.inr ⟨φ, hφ, rfl⟩)
  let z (φ : Module.Dual ℂ V) : B := if hφ : φ ∈ a.support then (ha' φ hφ).choose else 0
  have hz (φ : Module.Dual ℂ V) (hφ : φ ∈ a.support) : i (z φ) = a φ := by
    rw [show z φ = (ha' φ hφ).choose from dif_pos hφ]
    exact (ha' φ hφ).choose_spec
  have hb :
      y * y - y = ∑ φ ∈ a.support, z φ * stabilizerCoefficient d v φ := by
    apply hi
    calc
      i (y * y - y) = i y * i y - i y := by rw [map_sub, map_mul]
      _ = x * x - x := congrArg (fun w ↦ w * w - w) (show i y = x from hy)
      _ = ∑ φ ∈ a.support, a φ * stabilizerCoefficient c v φ := ha.symm
      _ = ∑ φ ∈ a.support, i (z φ * stabilizerCoefficient d v φ) := by
        apply Finset.sum_congr rfl
        intro φ hφ
        exact ((map_mul i _ _).trans
          (congrArg₂ (· * ·) (hz φ hφ) (stabilizerCoefficient_map d v i c hd φ))).symm
      _ = i (∑ φ ∈ a.support, z φ * stabilizerCoefficient d v φ) :=
        (map_sum i _ _).symm
  let s := rationalStabilizerRestriction d v
  have hsφ (φ : Module.Dual ℂ V) : s (stabilizerCoefficient d v φ) = 0 := by
    have h : stabilizerCoefficient d v φ ∈ rationalStabilizerIdeal d.coact v := by
      rw [rationalStabilizerIdeal_eq_span_coefficients d v]
      exact Ideal.subset_span ⟨φ, rfl⟩
    rw [← rationalStabilizerRestriction_kernel d v] at h
    exact h
  have hs : s y * s y = s y := by
    apply sub_eq_zero.mp
    rw [← map_mul, ← map_sub, hb, map_sum]
    simp only [map_mul, hsφ, mul_zero, Finset.sum_const_zero]
  let k : B →ₐ[ℂ] rationalStabilizerCoordinate c v := r.toAlgHom.comp i.toAlgHom
  have hk : rationalStabilizerIdeal d.coact v ≤ RingHom.ker k.toRingHom := by
    rw [rationalStabilizerIdeal_eq_span_coefficients d v]
    apply Ideal.span_le.mpr
    rintro _ ⟨φ, rfl⟩
    change r (i (stabilizerCoefficient d v φ)) = 0
    rw [stabilizerCoefficient_map d v i c hd]
    have hh : stabilizerCoefficient c v φ ∈ rationalStabilizerIdeal c.coact v := by
      rw [rationalStabilizerIdeal_eq_span_coefficients c v]
      exact Ideal.subset_span ⟨φ, rfl⟩
    rwa [← rationalStabilizerRestriction_kernel c v] at hh
  let f : rationalStabilizerCoordinate d v →ₐ[ℂ] rationalStabilizerCoordinate c v :=
    Ideal.Quotient.liftₐ (rationalStabilizerHopfIdeal d v).toIdeal k
      (by rw [rationalStabilizerHopfIdeal_toIdeal]; exact hk)
  have hf : f (s y) = r x := by
    change r (i y) = r x
    exact congrArg r hy
  rcases hfinite B i hi (coefficientHopfAlgebra_connected bN hconn) d hd (s y) hs with h | h
  · exact Or.inl (hf.symm.trans ((congrArg f h).trans (map_zero f)))
  · exact Or.inr (hf.symm.trans ((congrArg f h).trans (map_one f)))

end ClassicalFPP
