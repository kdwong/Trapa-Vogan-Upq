import ClassicalFPP.UnitaryBlockCharacters
import ClassicalFPP.PairComplex
import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality

/-! The supplied matrix character on the same actual joint module under isomorphism. -/

noncomputable section
open CategoryTheory Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

universe u

/-- A genuine isomorphism of joint modules preserves the matrix
infinitesimal character with its exact highest-weight normalization. -/
theorem unitaryMatrixInfinitesimalCharacter_pairIso
    {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}
    (M : UnitaryMatrixCoordinates F) {Y Y' : Representations.{u} P} (e : Y ≅ Y')
    (Λ : Fin (p + q) → ℝ) (h : M.HasMatrixInfinitesimalCharacter Y Λ) :
    M.HasMatrixInfinitesimalCharacter Y' Λ := by
  let T := Representations.linearMap e.hom
  have hT : Function.Surjective T := Representations.surjective_of_epi e.hom
  have hLie (x : UnitaryMatrixLie p q) (v : Y.V) :
      T (M.matrixAction Y x v) = M.matrixAction Y' x (T v) :=
    (Representations.morphism_intertwines e.hom).1 (M.lie.symm x) v
  have hU (a : UniversalEnvelopingAlgebra ℂ (UnitaryMatrixLie p q)) (v : Y.V) :
      T (lift ℂ (M.matrixAction Y) a v) = lift ℂ (M.matrixAction Y') a (T v) := by
    induction a using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
    | ι x => simpa only [lift_ι_apply] using hLie x v
    | algebraMap z => simp only [AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
        LinearMap.smul_apply, Module.End.one_apply, map_smul, map_one]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | mul a b ha hb => simp only [map_mul, Module.End.mul_apply, ha, hb]
  refine ⟨h.1, fun z ↦ ?_⟩
  obtain ⟨c, hc, hcz⟩ := h.2 z
  refine ⟨c, hc, fun v' ↦ ?_⟩
  obtain ⟨v, rfl⟩ := hT v'
  rw [← hU, hcz, map_smul]

/-- The standard block character belongs to every genuinely isomorphic
actual joint module, with its full signed coordinate list unchanged. -/
theorem unitaryMatrixRealizesBlockData_actualModule
    {A₀ g : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
    [LieRing g] [LieAlgebra ℂ g] {p q : ℕ}
    {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {F : UnitarySignatureContext P p q}
    (M : UnitaryMatrixCoordinates F) (hM : M.RealizesBlockData)
    (d : UnitaryBlockDatum p q) (hd : d.IsValid) (Y : Representations.{u} P)
    (e : F.representation d ≅ Y) :
    ∃ Λ : Fin (p + q) → ℝ, (List.ofFn Λ).Perm d.signedCoordinateList ∧
      M.HasMatrixInfinitesimalCharacter Y Λ := by
  obtain ⟨Λ, hΛ, hχ⟩ := (hM d hd).2.1
  exact ⟨Λ, hΛ, unitaryMatrixInfinitesimalCharacter_pairIso M e Λ hχ⟩

end ClassicalFPP.SectionFour
