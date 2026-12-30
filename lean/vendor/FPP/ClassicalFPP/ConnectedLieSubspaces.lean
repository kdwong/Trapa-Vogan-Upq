import ClassicalFPP.HopfCotangentInjection
import ClassicalFPP.CompactTypeCoinvariants

noncomputable section

open TauCeti.Comodule Langlands.AlgebraicGeometry Langlands.LinearAlgebraicGroups
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ClassicalFPP.RationalComodule

variable {B : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]

/-- In the original connected point-separated coordinate algebra, an ideal contained
in the augmentation ideal and stable under all invariant derivations vanishes. -/
theorem invariantDerivationStableIdeal_eq_bot_of_connected
    (hB : AlgebraicPointsSeparate B) (hconn : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (I : Ideal B) (hI : I ≤ hopfAugmentationIdeal ℂ B)
    (hstable : ∀ (D : AlgebraicGroupLieAlgebra ℂ B) a, a ∈ I → D.val a ∈ I) : I = ⊥ := by
  letI : IsDomain B := isDomain_of_connected_algebraicPointsSeparate hB hconn
  apply bot_unique
  intro a ha
  obtain ⟨D, hD, haD⟩ :=
    TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := ℂ) a
  letI : Module.Finite ℂ D.toSubmodule := hD
  let N := D.toRegularSubcomodule
  letI : Module.Finite ℂ N := D.toRegularSubcomodule_finite
  let b := Module.finBasis ℂ N
  let H := coefficientHopfAlgebra (B := B) b
  let f := coefficientHopfInclusion (B := B) b
  have hsurj : Function.Surjective (hopfTangentRestriction f) :=
    coefficientHopfTangentRestriction_surjective b hB hconn
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ H) :=
    Module.Finite.of_surjective (hopfTangentRestriction f) hsurj
  letI : FiniteDimensional ℂ (hopfAugmentationIdeal ℂ H).Cotangent :=
    finiteDimensional_augmentationCotangent
  letI : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing ℂ H
  letI : IsDomain H := coefficientHopfAlgebra_isDomain b hconn
  let J := Ideal.comap f.toAlgHom.toRingHom I
  have hJ : J ≤ hopfAugmentationIdeal ℂ H := by
    intro x hx
    have h := hI hx
    change Coalgebra.counit (R := ℂ) (f x) = 0 at h
    change Coalgebra.counit (R := ℂ) x = 0
    exact (CoalgHomClass.counit_comp_apply f x).symm.trans h
  have hJstable (d : AlgebraicGroupLieAlgebra ℂ H) (x : H) (hx : x ∈ J) : d.val x ∈ J := by
    obtain ⟨d', rfl⟩ := hsurj d
    change f ((hopfTangentRestriction f d').val x) ∈ I
    rw [hopfTangentRestriction_derivation]
    exact hstable d' (f x) hx
  have hzero : J = ⊥ := invariantDerivationStableIdeal_eq_bot_of_noetherian_domain J hJ hJstable
  have hcoeff := matrixCoefficient_mem_range_coefficientHopfInclusion (B := B) b
    ((Coalgebra.counit (R := ℂ) (A := B)).comp (SMulMemClass.subtype N)) (⟨a, haD⟩ : N)
  rw [matrixCoefficient_counit_comp_subtype N] at hcoeff
  obtain ⟨a', ha'⟩ := hcoeff
  change f a' = a at ha'
  have ha'J : a' ∈ J := by
    change f a' ∈ I
    rwa [ha']
  have ha'0 : a' = 0 := by simpa only [hzero, Ideal.mem_bot] using ha'J
  change a = 0
  rw [← ha', ha'0, map_zero]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]

/-- Lie stability forces each original matrix coefficient against the linear
annihilator of the subspace to vanish identically. -/
theorem lieStable_matrixCoefficient_eq_zero_of_connected
    (hB : AlgebraicPointsSeparate B) (hconn : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (S : Submodule ℂ V)
    (hS : ∀ (D : AlgebraicGroupLieAlgebra ℂ B) v, v ∈ S → lieAction V D v ∈ S)
    (φ : Module.Dual ℂ V) (hφ : φ ∈ S.dualAnnihilator) (v : V) (hv : v ∈ S) :
    matrixCoefficient (C := B) φ v = 0 := by
  have hzero := invariantDerivationStableIdeal_eq_bot_of_connected hB hconn
    (subspaceCoefficientIdeal (B := B) S) (subspaceCoefficientIdeal_le_augmentation S)
    (fun D _ ha ↦ subspaceCoefficientIdeal_derivation_mem S hS D ha)
  have hmem : matrixCoefficient (C := B) φ v ∈ subspaceCoefficientIdeal (B := B) S :=
    Ideal.subset_span ⟨φ, hφ, v, hv, rfl⟩
  simpa only [hzero, Ideal.mem_bot] using hmem

private theorem point_matrixCoefficient (p : B →ₐ[ℂ] ℂ) (φ : Module.Dual ℂ V) (v : V) :
    φ (atPoint p (inferInstance : TauCeti.Comodule ℂ B V) v) = p (matrixCoefficient (C := B) φ v) := by
  rw [matrixCoefficient_def]
  change φ (LinearMap.tensorComponent p.toLinearMap (coact (R := ℂ) (C := B) v)) = _
  induction coact (R := ℂ) (C := B) v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp only [LinearMap.tensorComponent_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, TensorProduct.lid_tmul, map_smul, AlgHom.toLinearMap_apply,
      smul_eq_mul, mul_comm]

/-- Every Lie-stable subspace of a rational representation of the original connected
group is a subcomodule, with exactly its original underlying subspace. -/
def lieStableSubcomoduleOfConnected
    (hB : AlgebraicPointsSeparate B) (hconn : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (S : Submodule ℂ V)
    (hS : ∀ (D : AlgebraicGroupLieAlgebra ℂ B) v, v ∈ S → lieAction V D v ∈ S) :
    TauCeti.Subcomodule ℂ B V :=
  subcomoduleOfAlgebraicPoints hB inferInstance S (fun p v hv ↦ by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S _).mp
    intro φ hφ
    rw [point_matrixCoefficient, lieStable_matrixCoefficient_eq_zero_of_connected hB hconn S hS φ hφ v hv,
      map_zero])

theorem lieStableSubcomoduleOfConnected_toSubmodule
    (hB : AlgebraicPointsSeparate B) (hconn : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (S : Submodule ℂ V)
    (hS : ∀ (D : AlgebraicGroupLieAlgebra ℂ B) v, v ∈ S → lieAction V D v ∈ S) :
    (lieStableSubcomoduleOfConnected hB hconn S hS).toSubmodule = S := rfl

end ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

open ClassicalFPP.RationalComodule

variable {B g : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [P.Presentation]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (T : Representations P)

local instance : LieRingModule g T.V := LieRingModule.compLieHom T.V T.action
local instance : LieModule ℂ g T.V := LieModule.compLieHom T.V T.action

/-- For a connected rational pair, irreducibility implies irreducibility
for the differentiated Lie algebra action. -/
theorem lieIrreducible_of_connected (hB : AlgebraicPointsSeparate B)
    (hconn : ∀ e : B, e * e = e → e = 0 ∨ e = 1) (hT : T.IsIrreducible) :
    LieModule.IsIrreducible ℂ g T.V := by
  letI := T.coaction
  letI : Nontrivial T.V := hT.1
  apply LieModule.IsIrreducible.mk
  intro S hS
  have hs : ∀ (D : AlgebraicGroupLieAlgebra ℂ B) v,
      v ∈ S.toSubmodule → lieAction T.V D v ∈ S.toSubmodule := by
    intro D v hv
    have hd := LinearMap.congr_fun (T.differential D) v
    exact hd ▸ S.lie_mem (x := P.inclusion D) hv
  let N := lieStableSubcomoduleOfConnected hB hconn S.toSubmodule hs
  have hN : N.toSubmodule = S.toSubmodule := lieStableSubcomoduleOfConnected_toSubmodule _ _ _ _
  have hstable : ∀ Y v, v ∈ N → T.action Y v ∈ N := by
    intro Y v hv
    change v ∈ N.toSubmodule at hv
    change T.action Y v ∈ N.toSubmodule
    rw [hN] at hv ⊢
    exact S.lie_mem hv
  rcases hT.2 N hstable with hbot | htop
  · have he : S.toSubmodule = ⊥ := hN.symm.trans (TauCeti.Subcomodule.toSubmodule_eq_bot.mpr hbot)
    exact (hS (LieSubmodule.toSubmodule_injective he)).elim
  · exact LieSubmodule.toSubmodule_injective
      (hN.symm.trans (TauCeti.Subcomodule.toSubmodule_eq_top.mpr htop))

end ClassicalFPP.Representations

namespace ClassicalFPP.CartanPair

open ClassicalFPP.RationalComodule

universe u
variable {A₀ g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (T : Representations.{u} (P.compactLiePair hC))

local instance : LieRingModule P.k T.V := LieRingModule.compLieHom T.V T.action
local instance : LieModule ℂ P.k T.V := LieModule.compLieHom T.V T.action

/-- Original rational pair irreducibility implies Lie irreducibility when the original
compact coordinate algebra is connected. No smooth representation is used. -/
theorem compactType_lieIrreducible_of_connected
    (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1) (hT : T.IsIrreducible) :
    LieModule.IsIrreducible ℂ P.k T.V := by
  let _ : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₀)) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  exact T.lieIrreducible_of_connected hC hconn hT

end ClassicalFPP.CartanPair

namespace ClassicalFPP.ProperThetaStableParabolic

open ClassicalFPP.RationalComodule
open LieAlgebra

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]

local notation "OT" => Q.compactOppositeTypeCoefficient hC hB T
local notation "QT" => Q.CompactOppositeNilradicalCoinvariants hC hB (OT)
local notation "cQT" => Q.compactOppositeNilradicalCoinvariantCoaction hC hB (OT)

/-- The actual rational compact nilradical quotient is simple under original pair
irreducibility and connectedness, with the original positive reference form. -/
theorem compactType_nilradicalCoinvariants_simple_of_connected
    (hconn : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1) (hT : T.IsIrreducible)
    (hreal : P.AdjointDefinedOverReal)
    (H : T.InvariantHermitianForm (P.compactLiePairConjugation hC hreal))
    (hp : ∀ v : T.V, v ≠ 0 → 0 < (H.toForm v v).re) :
    letI := cQT
    Nontrivial (QT) ∧ ∀ S : TauCeti.Subcomodule ℂ B (QT), S = ⊥ ∨ S = ⊤ := by
  letI : LieRingModule P.k T.V := LieRingModule.compLieHom T.V T.action
  letI : LieModule ℂ P.k T.V := LieModule.compLieHom T.V T.action
  letI : LieModule.IsIrreducible ℂ P.k T.V := P.compactType_lieIrreducible_of_connected hC T hconn hT
  exact Q.compactType_nilradicalCoinvariants_simple_of_lieIrreducible hC hB T hreal H hp

end ClassicalFPP.ProperThetaStableParabolic
