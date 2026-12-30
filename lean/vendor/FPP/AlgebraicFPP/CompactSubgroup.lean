import AlgebraicFPP.CompactTopology
import AlgebraicFPP.RegularDifferential
import AlgebraicFPP.MaximalCompact
import AlgebraicFPP.AdjointReal

/-! The real form and averaging group of a maximal compact subgroup. -/
noncomputable section

open LieAlgebra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct ComplexConjugate
namespace ClassicalFPP.ClassicalLinearRealGroup
open RationalComodule
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing K] [HopfAlgebra ℝ K]

/-- The real compact group separates regular functions on its complexification. -/
theorem IsCoordinateRestriction.separating {r : A →ₐc[ℝ] K} (h : IsCoordinateRestriction r) :
    SeparatingPointFamily (fun k : K →ₐ[ℝ] ℝ ↦ complexPoint K k) := by
  apply (complexPointFamily_separating_iff (fun k : K →ₐ[ℝ] ℝ ↦ k)).mpr
  intro a b he
  obtain ⟨x,hx⟩ := h.1 (a - b)
  apply sub_eq_zero.mp
  rw [← hx]
  exact h.2 x fun k ↦ by rw [hx, map_sub, he k, sub_self]

local notation "𝔤₀" => AlgebraicGroupLieAlgebra ℝ A
local notation "𝔤" => ℂ ⊗[ℝ] 𝔤₀
variable [FiniteDimensional ℝ (AlgebraicGroupLieAlgebra ℝ A)] {G : ClassicalLinearRealGroup A}


/-- On the complexified Lie algebra the compact adjoint action commutes with
conjugation. This follows by differentiating real regular functions. -/
theorem HasCompactPair.adjoint_real :
    letI := G.simple
    ∀ {P : CartanPair K 𝔤₀}, G.HasCompactPair P → P.AdjointDefinedOverReal := by
  letI := G.simple
  intro P h
  obtain ⟨r,hr,hk,_,ha⟩ := h
  let C := hk.realization hr.1 hr.separating
  apply C.adjoint_real_iff.mpr
  intro k X
  letI := P.adjoint
  let p := (C.point k).ofConv
  let t := fun Y : 𝔤 ↦ TauCeti.Comodule.coactComponent (complexPoint K p).toLinearMap Y
  change t (complexificationConjugation 𝔤₀ X) = complexificationConjugation 𝔤₀ (t X)
  dsimp only [t]
  apply differential_ext
  intro a
  rw [differential_conjugate, ha p _ a, ha p _ a, differential_conjugate]

open CategoryTheory AlgebraicGeometry Scheme Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj

/-- The compact coordinate algebra is finitely generated since the
restriction of regular functions is surjective. -/
theorem HasCompactPair.finite_type :
    letI := G.simple
    ∀ {P : CartanPair K 𝔤₀}, G.HasCompactPair P → Algebra.FiniteType ℂ (ℂ ⊗[ℝ] K) := by
  letI := G.simple
  intro P h
  obtain ⟨r,hr,_⟩ := h
  letI := G.finiteType
  letI : Algebra.FiniteType ℝ K := Algebra.FiniteType.of_surjective r.toAlgHom hr.1
  infer_instance

/-- The real points give a compact realization suitable for Haar integration,
and connectedness also holds for the algebraic complexification. -/
theorem HasCompactPair.realization [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] K)] :
    letI := G.simple
    ∀ {P : CartanPair K 𝔤₀}, G.HasCompactPair P →
      ∃ C : ABPTV.CompactRealization K, ConnectedSpace C.K ∧ SecondCountableTopology C.K ∧
        ∀ e : ℂ ⊗[ℝ] K, e * e = e → e = 0 ∨ e = 1 := by
  letI := G.simple
  intro P h
  obtain ⟨r,hr,hk,_⟩ := h
  let C := hk.realization hr.1 hr.separating
  letI : ConnectedSpace C.K := (hk.real_points hr.1).2
  have hi : Function.Injective C.point :=
    (Spec.mapMulEquiv (R := ℝ) (S := K) (T := ℝ)).symm.injective
  exact ⟨C,inferInstance,C.secondCountable hi,C.connected⟩

/-- Haar averaging on the given compact group proves linear reductivity.
It is independent of the choice of Cartan and of the module. -/
theorem HasCompactPair.reductive :
    letI := G.simple
    ∀ {P : CartanPair K 𝔤₀}, G.HasCompactPair P → IsLinearlyReductive.{0} (ℂ ⊗[ℝ] K) := by
  letI := G.simple
  intro P h
  letI := HasCompactPair.finite_type (G := G) h
  obtain ⟨C,_⟩ := HasCompactPair.realization (G := G) h
  exact C.linearlyReductive

end ClassicalFPP.ClassicalLinearRealGroup
