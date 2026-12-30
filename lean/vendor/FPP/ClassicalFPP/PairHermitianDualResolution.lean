import ClassicalFPP.HermitianDualSelfAdjunction
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Abelian.Projective.Resolution

noncomputable section

open CategoryTheory Opposite WithConv
open ClassicalFPP.CompactHecke ClassicalFPP.RationalComodule

namespace ClassicalFPP.Representations

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation] (γ : PairConjugation P) (hB : AlgebraicPointsSeparate B)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : IsLeftIntegral l) (h₁ : l (1 : B) = 1)

local notation "D" => restrictedHermitianDualFunctor γ hB hP

include l hl h₁ in
/-- Over a Hopf algebra with a normalized integral, Hermitian duality takes a projective
algebraic joint module to an injective one. -/
theorem restrictedHermitianDual_injective_of_projective (X : Representations.{u} P) [Projective X] :
    Injective ((D).obj (op X)) := by
  have hD := Functor.preservesEpimorphisms_of_map_exact D
    (restrictedHermitianDualFunctor_map_exact γ hB hP l hl h₁)
  have hMono : (D).rightOp.PreservesMonomorphisms := by
    constructor
    intro Y Z f hf
    have he : Epi f.op := @op_epi_of_mono _ _ _ _ f hf
    have hm : Epi ((D).map f.op) := @Functor.map_epi _ _ _ _ D hD _ _ f.op he
    change Mono ((D).map f.op).op
    exact @op_mono_of_epi _ _ _ _ _ hm
  letI := hMono
  exact (restrictedHermitianDualAdjunction γ hB hP).map_injective (op X) inferInstance

set_option maxHeartbeats 800000 in
/-- Taking rational Hermitian duals termwise turns a projective resolution into an
injective resolution of the Hermitian dual module. -/
def restrictedHermitianDual_injectiveResolution (X : Representations.{u} P) (R : ProjectiveResolution X) :
    CategoryTheory.InjectiveResolution ((D).obj (op X)) := by
  let C : CochainComplex (Representations.{u} P) ℕ := ((D).mapHomologicalComplex (.up ℕ)).obj R.complex.op
  let S := ShortComplex.mk _ _ R.complex_d_comp_π_f_zero
  let a : (D).obj (op X) ⟶ C.X 0 := (S.op.map D).f
  have ha : a ≫ C.d 0 1 = 0 := (S.op.map D).zero
  have he : (ShortComplex.mk _ _ ha).Exact :=
    restrictedHermitianDualFunctor_map_exact γ hB hP l hl h₁ S.op
      (S.exact_op_iff.mpr R.exact₀)
  letI : (D).PreservesMonomorphisms := Functor.preservesMonomorphisms_of_map_exact D
    (restrictedHermitianDualFunctor_map_exact γ hB hP l hl h₁)
  have hm : Mono a := by
    change Mono ((D).map (R.π.f 0).op)
    infer_instance
  let ι := (CochainComplex.fromSingle₀Equiv C _).symm ⟨a, ha⟩
  refine ⟨C, fun n ↦ restrictedHermitianDual_injective_of_projective γ hB hP l hl h₁ (R.complex.X n),
    ι, ⟨fun n ↦ ?_⟩⟩
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2 ⟨he, hm⟩
      exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by
          change (𝟙 (((CochainComplex.single₀ (Representations P)).obj ((D).obj (op X))).X 0)) ≫ ι.f 0 =
            a ≫ 𝟙 (C.X 0)
          rw [Category.id_comp, Category.comp_id]
          simp [ι, CochainComplex.fromSingle₀Equiv_symm_apply_f_zero])
        (by
          change (𝟙 (C.X 0)) ≫ C.d 0 1 = C.d 0 1 ≫ 𝟙 (C.X 1)
          rw [Category.id_comp, Category.comp_id])
    all_goals first | rfl | exact C.shape 0 0 (by simp)
  | succ n =>
    rw [quasiIsoAt_iff_exactAt]
    · rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
      let S' := ShortComplex.mk _ _ (R.complex.d_comp_d (n + 2) (n + 1) n)
      change (S'.op.map D).Exact
      exact restrictedHermitianDualFunctor_map_exact γ hB hP l hl h₁ S'.op
        (S'.exact_op_iff.mpr (R.exact_succ n))
    · exact CochainComplex.exactAt_succ_single_obj _ n

end ClassicalFPP.Representations
