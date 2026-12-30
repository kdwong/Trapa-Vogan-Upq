import ClassicalFPP.RelativeGradedBoundary
import ClassicalFPP.PolynomialKoszulGrading
import Mathlib.LinearAlgebra.ExteriorPower.Basis

noncomputable section

namespace ClassicalFPP.LieCochain

open scoped TensorProduct
open MvPolynomial Set.powersetCard
open TauCeti.UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g I J : Type*} [LieRing g] [LieAlgebra ℂ g] [LinearOrder I] [LinearOrder J] [Fintype I]
  (H : LieSubalgebra ℂ g) {P : Submodule ℂ g} (hP : IsCompl P H.toSubmodule)
  (b : Module.Basis I ℂ P) (e : Module.Basis J ℂ H)

local notation "QuotLie" => g ⧸ H.toSubmodule
local notation "Pol" => MvPolynomial I ℂ
local notation "F" => totalRelativeEnvelopingFiltration H
local notation "gr" => relativeEnvelopingDegreeEquiv H hP b e
local instance relativeGradedKoszulChainsAddGroup (n : ℕ) : AddCommGroup (Chains QuotLie Pol n) := TensorProduct.addCommGroup
local notation "∂g" => relativeEnvelopingGradedBoundary H

/-- The basis of the quotient obtained from a basis of a complementary subspace. -/
def quotientChainBasis : Module.Basis I ℂ QuotLie :=
  b.map (H.toSubmodule.quotientEquivOfIsCompl P hP.symm).symm

omit [LinearOrder I] [Fintype I] in
@[simp] theorem quotientChainBasis_apply (i : I) :
    quotientChainBasis H hP b i = H.toSubmodule.mkQ (b i : g) := by
  rw [quotientChainBasis, Module.Basis.map_apply, Submodule.quotientEquivOfIsCompl_symm_apply]
  rfl

private abbrev homogeneousChains (n r : ℕ) :=
  polynomialKoszulDegree (I := I) (W := QuotLie) n (r + 1)

private abbrev coords (n : ℕ) := polynomialPBWCoordinates (I := I) (W := QuotLie) n

private def homogeneousCoordinates (n r : ℕ) :
    homogeneousChains (I := I) H n r ≃ₗ[ℂ]
      finsuppDegreePiece (k := ℂ) (V := ⋀[ℂ]^n QuotLie) (fun a : I →₀ ℕ ↦ a.degree + n) (r + 1) :=
  (coords H n).ofSubmodules _ _
    (Submodule.map_comap_eq_of_surjective (coords H n).surjective _)

/-- The associated graded relative chains identify with homogeneous polynomial Koszul chains. -/
def relativeGradedKoszulEquiv (n r : ℕ) :
    FiltrationSuccessor (F n) r ≃ₗ[ℂ] homogeneousChains (I := I) H n r :=
  (gr n r).trans (homogeneousCoordinates H n r).symm

local notation "K" => relativeGradedKoszulEquiv H hP b e

omit [Fintype I] in
private theorem relativeGradedKoszulEquiv_coordinates (n r : ℕ) (z : FiltrationSuccessor (F n) r) :
    coords H n (K n r z : Chains QuotLie Pol n) = ((gr n r z).val : (I →₀ ℕ) →₀ ⋀[ℂ]^n QuotLie) :=
  congrArg Subtype.val ((homogeneousCoordinates (I := I) H n r).apply_symm_apply (gr n r z))

omit [Fintype I] in
private theorem relativeGradedKoszulEquiv_monomial (n : ℕ) (a : I →₀ ℕ) (v : Fin (n + 1) → I) :
    (K (n + 1) (a.degree + n) (relativeEnvelopingGradedMonomial H b n a
        (exteriorPower.ιMulti ℂ (n + 1) (fun j ↦ (b (v j) : g)))) : Chains QuotLie Pol (n + 1)) =
      exteriorPower.ιMulti ℂ (n + 1) (quotientChainBasis H hP b ∘ v) ⊗ₜ[ℂ] monomial a 1 := by
  apply (coords H (n + 1)).injective
  rw [relativeGradedKoszulEquiv_coordinates, relativeEnvelopingDegreeEquiv_monomial,
    polynomialPBWCoordinates_monomial, one_smul, exteriorPower.map_apply_ιMulti]
  congr 1

private theorem relativeGradedKoszul_boundary_monomial (n : ℕ) (a : I →₀ ℕ) (v : Fin (n + 1) → I) :
    let z := relativeEnvelopingGradedMonomial H b n a
      (exteriorPower.ιMulti ℂ (n + 1) (fun j ↦ (b (v j) : g)))
    (K n (a.degree + n) (∂g n (a.degree + n) z) : Chains QuotLie Pol n) =
      polynomialKoszulBoundary (quotientChainBasis H hP b) n
        (K (n + 1) (a.degree + n) z : Chains QuotLie Pol (n + 1)) := by
  dsimp only
  apply (coords H n).injective
  rw [relativeGradedKoszulEquiv_coordinates, relativeEnvelopingGradedBoundary_monomial,
    relativeGradedKoszulEquiv_monomial, polynomialKoszulBoundary_monomial]
  simp only [map_sum, map_zsmul, polynomialPBWCoordinates_monomial, one_smul]
  rfl

set_option maxRecDepth 1024 in
/-- In the polynomial coordinates the associated graded differential is the Koszul differential. -/
theorem relativeGradedKoszul_boundary (n r : ℕ) (z : FiltrationSuccessor (F (n + 1)) r) :
    (K n r (∂g n r z) : Chains QuotLie Pol n) =
      polynomialKoszulBoundary (quotientChainBasis H hP b) n (K (n + 1) r z : Chains QuotLie Pol (n + 1)) := by
  let D := homogeneousChains (I := I) H (n + 1) r
  let L : D →ₗ[ℂ] Chains QuotLie Pol n := (homogeneousChains (I := I) H n r).subtype.comp
    ((K n r).toLinearMap.comp ((∂g n r).comp (K (n + 1) r).symm.toLinearMap))
  let R : D →ₗ[ℂ] Chains QuotLie Pol n := (polynomialKoszulBoundary (quotientChainBasis H hP b) n).comp
    (homogeneousChains (I := I) H (n + 1) r).subtype
  let S := (LinearMap.ker (L - R)).map (homogeneousChains (I := I) H (n + 1) r).subtype
  have hS : polynomialKoszulDegree (I := I) (W := QuotLie) (n + 1) (r + 1) ≤ S := by
    apply polynomialKoszulDegree_le
    intro a w ha
    obtain rfl : r = a.degree + n := by omega
    let liftW : ⋀[ℂ]^(n + 1) QuotLie →ₗ[ℂ] homogeneousChains (I := I) H (n + 1) (a.degree + n) :=
      ((TensorProduct.mk ℂ (⋀[ℂ]^(n + 1) QuotLie) Pol).flip (monomial a 1)).codRestrict _
        (fun y ↦ polynomialKoszul_monomial_mem (n + 1) (a.degree + n + 1) y a 1 (by omega))
    have he : L.comp liftW = R.comp liftW := by
      apply ((quotientChainBasis H hP b).exteriorPower (n + 1)).ext
      intro s
      let v : Fin (n + 1) → I := ofFinEmbEquiv.symm s
      let z₀ := relativeEnvelopingGradedMonomial H b n a
        (exteriorPower.ιMulti ℂ (n + 1) (fun j ↦ (b (v j) : g)))
      have hx : liftW ((quotientChainBasis H hP b).exteriorPower (n + 1) s) =
          K (n + 1) (a.degree + n) z₀ := by
        apply Subtype.ext
        rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
        exact (relativeGradedKoszulEquiv_monomial H hP b e n a v).symm
      simp only [LinearMap.comp_apply, hx]
      change (K n (a.degree + n) (∂g n (a.degree + n)
          ((K (n + 1) (a.degree + n)).symm (K (n + 1) (a.degree + n) z₀))) : Chains QuotLie Pol n) =
        polynomialKoszulBoundary (quotientChainBasis H hP b) n (K (n + 1) (a.degree + n) z₀ : Chains QuotLie Pol (n + 1))
      rw [LinearEquiv.symm_apply_apply]
      exact relativeGradedKoszul_boundary_monomial H hP b e n a v
    have hw := LinearMap.congr_fun he w
    simp only [LinearMap.comp_apply] at hw
    have hk : liftW w ∈ LinearMap.ker (L - R) := LinearMap.mem_ker.mpr (sub_eq_zero.mpr hw)
    exact ⟨liftW w, hk, rfl⟩
  obtain ⟨y, hy, h⟩ := @hS (K (n + 1) r z : Chains QuotLie Pol (n + 1)) (K (n + 1) r z).property
  have h' : y = K (n + 1) r z := Subtype.ext h
  have he : L (K (n + 1) r z) = R (K (n + 1) r z) :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp (h' ▸ hy))
  change (K n r (∂g n r ((K (n + 1) r).symm (K (n + 1) r z))) : Chains QuotLie Pol n) = _ at he
  rwa [LinearEquiv.symm_apply_apply] at he


private abbrev envBracket : g →ₗ[ℂ] g →ₗ[ℂ] g := (LieAlgebra.ad ℂ g).toLinearMap
private abbrev relativeEnvelopingBoundary (n : ℕ) :=
  relativeBoundary envelopingChainAction envBracket H.toSubmodule
    (fun x y ↦ (lie_skew y x).symm) envelopingChainAction_compatible (fun x y z ↦ leibniz_lie x y z) n

local notation "∂" => relativeEnvelopingBoundary H

private theorem relativeEnvelopingBoundary_comp_zero (n : ℕ) : (∂ n).comp (∂ (n + 1)) = 0 :=
  relativeBoundary_square_zero envelopingChainAction envBracket H.toSubmodule
    (fun x y ↦ (lie_skew y x).symm) envelopingChainAction_compatible (fun x y z ↦ leibniz_lie x y z) n

private theorem relativeEnvelopingGradedBoundary_square_zero (n r : ℕ)
    (z : FiltrationSuccessor (F (n + 2)) r) : ∂g n r (∂g (n + 1) r z) = 0 := by
  obtain ⟨u, rfl⟩ := ((F (n + 2) r).comap (F (n + 2) (r + 1)).subtype).mkQ_surjective z
  have hz : ∂ n (∂ (n + 1) u) = 0 := LinearMap.congr_fun (relativeEnvelopingBoundary_comp_zero H n) u
  let q := ((F n r).comap (F n (r + 1)).subtype).mkQ
  let d₁ := restrictFiltration (F (n + 2)) (F (n + 1)) (∂ (n + 1))
    (totalRelativeEnvelopingBoundary_filtered H (n + 1)) (r + 1)
  let d₀ := restrictFiltration (F (n + 1)) (F n) (∂ n)
    (totalRelativeEnvelopingBoundary_filtered H n) (r + 1)
  have h : d₀ (d₁ u) = 0 := Subtype.ext hz
  change q (d₀ (d₁ u)) = 0
  rw [h, map_zero]

include hP b e in
/-- The associated graded relative enveloping complex is exact in positive exterior degrees. -/
theorem relativeEnvelopingGraded_exact (n r : ℕ) : Function.Exact (∂g (n + 1) r) (∂g n r) := by
  intro z
  constructor
  · intro hz
    have hc := relativeGradedKoszul_boundary H hP b e n r z
    rw [hz, map_zero] at hc
    obtain ⟨y, hy, he⟩ := polynomialKoszul_cycle_preimage (quotientChainBasis H hP b) n (r + 1)
      (Nat.succ_pos r) (K (n + 1) r z) (K (n + 1) r z).property hc.symm
    obtain ⟨u, hu⟩ := (K (n + 2) r).surjective ⟨y, hy⟩
    refine ⟨u, (K (n + 1) r).injective (Subtype.ext ?_)⟩
    have huv : (K (n + 2) r u : Chains QuotLie Pol (n + 2)) = y := congrArg Subtype.val hu
    exact (relativeGradedKoszul_boundary H hP b e (n + 1) r u).trans ((congrArg _ huv).trans he)
  · rintro ⟨u, rfl⟩
    exact relativeEnvelopingGradedBoundary_square_zero H n r u

include hP b e in
/-- The relative enveloping complex is exact in every positive exterior degree. -/
theorem relativeEnveloping_exact (n : ℕ) : Function.Exact (∂ (n + 1)) (∂ n) := by
  let hf := totalRelativeEnvelopingBoundary_filtered H (n + 1)
  let hg := totalRelativeEnvelopingBoundary_filtered H n
  refine exact_of_successiveFiltration (F (n + 2)) (F (n + 1)) (F n) (∂ (n + 1)) (∂ n)
    (relativeEnvelopingBoundary_comp_zero H n) hf hg (totalRelativeEnvelopingFiltration_exhaustive H (n + 1))
    ?_ (relativeEnvelopingGraded_exact H hP b e n)
  intro z
  have hz₀ : (z : RelativeChains envelopingChainAction envBracket H.toSubmodule (n + 1)) ∈
      (⊥ : Submodule ℂ _) := by
    simpa only [totalRelativeEnvelopingFiltration, if_neg (Nat.not_succ_le_zero n)] using z.property
  have hz : z = 0 := Subtype.ext ((Submodule.mem_bot ℂ).mp hz₀)
  subst z
  simp only [map_zero, true_iff]
  exact ⟨0, map_zero _⟩

/-- A finite-dimensional Lie algebra needs no prescribed choice of Poincaré–Birkhoff–Witt bases. -/
theorem relativeEnveloping_exact_of_finiteDimensional [FiniteDimensional ℂ g] (n : ℕ) :
    Function.Exact (∂ (n + 1)) (∂ n) := by
  obtain ⟨P, hP⟩ := H.toSubmodule.exists_isCompl
  exact relativeEnveloping_exact H hP.symm (Module.finBasis ℂ P) (Module.finBasis ℂ H) n

end ClassicalFPP.LieCochain
