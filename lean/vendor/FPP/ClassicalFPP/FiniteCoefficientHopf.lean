import ClassicalFPP.ConnectedHopfDomain
import ClassicalFPP.RationalPointSeparation
import TauCeti.Algebra.AlgebraicGroup.Representation.Embedding
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Kernel
import Mathlib.RingTheory.HopfAlgebra.Quotient

noncomputable section

open TauCeti.Comodule Langlands.AlgebraicGeometry

namespace ClassicalFPP.RationalComodule

universe u v w

variable {K : Type u} [Field K] {B : Type v} [CommRing B] [HopfAlgebra K B]
  {V : Type w} [AddCommGroup V] [Module K V] [TauCeti.Comodule K B V]
  {n : ℕ} (b : Module.Basis (Fin n) K V)

/-- The finite coefficient Hopf algebra is the kernel quotient of the original
representation's coordinate morphism. -/
abbrev coefficientHopfAlgebra :=
  TauCeti.GeneralLinear.coordinateHopfAlgebra K n ⧸
    (TauCeti.HopfIdeal.ker (coordinateBialgHom (H := B) b)).toIdeal

/-- The original general-linear coordinate morphism factors through its kernel quotient. -/
def coefficientHopfQuotient :
    TauCeti.GeneralLinear.coordinateHopfAlgebra K n →ₐc[K] coefficientHopfAlgebra (B := B) b :=
  Bialgebra.Quotient.mkBialgHom _

/-- The coefficient Hopf algebra maps into the original coordinate algebra. -/
def coefficientHopfInclusion : coefficientHopfAlgebra (B := B) b →ₐc[K] B :=
  Bialgebra.Quotient.liftBialgHom _ (coordinateBialgHom (H := B) b)
    (TauCeti.HopfIdeal.ker_toIdeal _).le

theorem coefficientHopfInclusion_quotient
    (a : TauCeti.GeneralLinear.coordinateHopfAlgebra K n) :
    coefficientHopfInclusion (B := B) b (coefficientHopfQuotient (B := B) b a) =
      coordinateBialgHom (H := B) b a := rfl

/-- The coefficient Hopf algebra embeds into the original coordinate algebra. -/
theorem coefficientHopfInclusion_injective : Function.Injective (coefficientHopfInclusion (B := B) b) := by
  apply (injective_iff_map_eq_zero (coefficientHopfInclusion (B := B) b)).2
  intro q
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  change coordinateBialgHom (H := B) b a = 0 → _
  intro ha
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((TauCeti.HopfIdeal.mem_ker _).mpr ha)

instance coefficientHopfAlgebra_finiteType : Algebra.FiniteType K (coefficientHopfAlgebra (B := B) b) :=
  Algebra.FiniteType.of_surjective (coefficientHopfQuotient (B := B) b).toAlgHom
    (Bialgebra.Quotient.mkBialgHom_surjective (R := K) _)

/-- Every original matrix coefficient belongs to this actual Hopf algebra. -/
theorem matrixCoefficient_mem_range_coefficientHopfInclusion
    (φ : Module.Dual K V) (v : V) :
    matrixCoefficient (C := B) φ v ∈ (coefficientHopfInclusion (B := B) b).toAlgHom.range := by
  obtain ⟨a, ha⟩ := matrixCoefficientSubalgebra_le_coordinateBialgHom_range (H := B) b
    (matrixCoefficient_mem_subalgebra (C := B) φ v)
  exact ⟨coefficientHopfQuotient (B := B) b a, (coefficientHopfInclusion_quotient b a).trans ha⟩

/-- Connectedness descends to the coefficient Hopf algebra through the original inclusion. -/
theorem coefficientHopfAlgebra_connected
    (hconn : ∀ e : B, e * e = e → e = 0 ∨ e = 1) :
    ∀ e : coefficientHopfAlgebra (B := B) b, e * e = e → e = 0 ∨ e = 1 := by
  intro e he
  have hi := coefficientHopfInclusion_injective (B := B) b
  rcases hconn _ (by simpa only [map_mul] using congrArg (coefficientHopfInclusion (B := B) b) he)
    with hz | ho
  · exact Or.inl (hi (hz.trans (map_zero _).symm))
  · exact Or.inr (hi (ho.trans (map_one _).symm))

instance coefficientHopfAlgebra_isReduced [IsReduced B] : IsReduced (coefficientHopfAlgebra (B := B) b) :=
  isReduced_of_injective (coefficientHopfInclusion (B := B) b) (coefficientHopfInclusion_injective b)

/-- A connected reduced original coordinate algebra has an integral finite coefficient
Hopf algebra; no finite-type hypothesis on the original algebra is required. -/
theorem coefficientHopfAlgebra_isDomain [IsAlgClosed K] [IsReduced B]
    (hconn : ∀ e : B, e * e = e → e = 0 ∨ e = 1) :
    IsDomain (coefficientHopfAlgebra (B := B) b) :=
  ClassicalFPP.isDomain_of_connected_reduced_finiteType_hopf (K := K)
    (coefficientHopfAlgebra_connected b hconn)

/-- The augmentation powers of the actual finite coefficient Hopf algebra are separated. -/
theorem coefficientHopfAlgebra_augmentation_separated [IsAlgClosed K] [IsReduced B]
    (hconn : ∀ e : B, e * e = e → e = 0 ∨ e = 1) :
    (⨅ m : ℕ, (hopfAugmentationIdeal K (coefficientHopfAlgebra (B := B) b)) ^ m) = ⊥ :=
  ClassicalFPP.augmentation_iInf_pow_eq_bot_of_connected_reduced_finiteType
    (K := K) (coefficientHopfAlgebra_connected b hconn)

include K in
/-- The original connected reduced coordinate Hopf algebra is a domain, even without
finite type. Apply the finite coefficient construction to a regular subcomodule
containing the two proposed zero divisors. -/
theorem isDomain_of_connected_reduced_hopf [IsAlgClosed K] [IsReduced B]
    (hconn : ∀ e : B, e * e = e → e = 0 ∨ e = 1) : IsDomain B := by
  letI : Nontrivial B := (Bialgebra.counitAlgHom K B).domain_nontrivial
  haveI : NoZeroDivisors B := ⟨fun {x y} hxy ↦ by
    obtain ⟨D, hD, hs⟩ :=
      TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_of_setFinite
        (k := K) (C := B) {x, y} (by simp)
    letI : Module.Finite K D.toSubmodule := hD
    let N := D.toRegularSubcomodule
    letI : Module.Finite K N := D.toRegularSubcomodule_finite
    let b := Module.finBasis K N
    let f := coefficientHopfInclusion (B := B) b
    have hc (z : B) (hz : z ∈ D) : z ∈ f.toAlgHom.range := by
      have h := matrixCoefficient_mem_range_coefficientHopfInclusion (B := B) b
          ((Coalgebra.counit (R := K) (A := B)).comp (SMulMemClass.subtype N))
          (⟨z, hz⟩ : N)
      rw [matrixCoefficient_counit_comp_subtype N] at h
      exact h
    obtain ⟨x', hx⟩ := hc x (hs (by simp))
    obtain ⟨y', hy⟩ := hc y (hs (by simp))
    change f x' = x at hx
    change f y' = y at hy
    letI : IsDomain (coefficientHopfAlgebra (B := B) b) := coefficientHopfAlgebra_isDomain b hconn
    have hxy' : x' * y' = 0 := (coefficientHopfInclusion_injective b) (by
      change f (x' * y') = f 0
      rw [map_mul, hx, hy, hxy, map_zero])
    rcases mul_eq_zero.mp hxy' with hx' | hy'
    · left
      rw [← hx, hx', map_zero]
    · right
      rw [← hy, hy', map_zero]⟩
  exact NoZeroDivisors.to_isDomain B

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.RationalComodule

/-- Separation by complex points implies reducedness, without finite type. -/
theorem isReduced_of_algebraicPointsSeparate {B : Type*} [CommRing B] [Algebra ℂ B]
    (hB : AlgebraicPointsSeparate B) : IsReduced B := by
  constructor
  intro a ha
  apply hB a 0
  intro p
  simpa only [map_zero] using (ha.map p).eq_zero

/-- The original connected point-separated complex coordinate algebra is a domain. -/
theorem isDomain_of_connected_algebraicPointsSeparate {B : Type*} [CommRing B] [HopfAlgebra ℂ B]
    (hB : AlgebraicPointsSeparate B) (hconn : ∀ e : B, e * e = e → e = 0 ∨ e = 1) :
    IsDomain B := by
  letI : IsReduced B := isReduced_of_algebraicPointsSeparate hB
  exact isDomain_of_connected_reduced_hopf (K := ℂ) hconn

end ClassicalFPP.RationalComodule
