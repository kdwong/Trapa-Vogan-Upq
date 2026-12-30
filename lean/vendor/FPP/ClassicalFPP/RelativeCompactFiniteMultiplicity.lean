import ClassicalFPP.HomAlongCoaction
import ClassicalFPP.LieRestrictionTensor
import ClassicalFPP.RelativePairCoefficients
import ClassicalFPP.PairTensorAdjunction
import Mathlib.LinearAlgebra.ExteriorPower.Basis

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A B k : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing k] [LieAlgebra ℂ k] [FiniteDimensional ℂ k]
  (H : LieSubalgebra ℂ k) {K : GKCoordinates A k} [K.Presentation] {M : GKCoordinates B k} [M.Presentation]
  (J : GKCoordinates B H) [J.Presentation] (hM : EnvelopingCoaction.PreservesBracket M.adjoint)
  (hJad : (H.incl.toLinearMap.rTensor B).comp J.adjoint.coact =
    M.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B) (hJin : H.incl.comp J.inclusion = M.inclusion)
  (hMd : ∀ D x, LinearMap.tensorComponent (tangentFunctional B D) (M.adjoint.coact x) =
    ⁅M.inclusion D, x⁆)
  (hJ : Function.Surjective J.inclusion)

/-- The degree term of relative compact cochains is the rational
multiplicity of the exterior tensor coefficient. -/
def relativePairCochainTensorHomEquiv
    (T V : Representations.{u} M) [FiniteDimensional ℂ T.V] (n : ℕ) :
    letI := (tensorProduct (relativeExteriorGKModule H M J hM hJad hB hJin hMd n)
      ((restrictLieFunctor H.incl hJin hJad).obj T) hB).coaction
    letI := V.coaction
    let S := tensorProduct (relativeExteriorGKModule H M J hM hJad hB hJin hMd n)
      ((restrictLieFunctor H.incl hJin hJad).obj T) hB
    Hom ℂ B S.V V.V ≃ₗ[ℂ]
      (relativePairCochainComplex H M J hM hJad hB hJin hMd
        ((tensorRight (finiteDualModule hB T) hB).obj V) hJ).X n := by
  let R := restrictLieFunctor H.incl hJin hJad
  let W := relativeExteriorGKModule H M J hM hJad hB hJin hMd n
  let T₀ := R.obj T
  let V₀ := R.obj V
  letI : FiniteDimensional ℂ T₀.V := inferInstanceAs (FiniteDimensional ℂ T.V)
  let D := (tensorRight (finiteDualModule hB T₀) hB).obj V₀
  let S := tensorProduct W T₀ hB
  let e := (tensorDualHomLinearEquiv hB T₀ W V₀).trans (fullCompactHomEquiv hJ W D)
  let f := relativePairCochainHomEquiv H M J hM hJad hB hJin hMd
    ((tensorRight (finiteDualModule hB T) hB).obj V) n
  have hV₀ : V₀.coaction = V.coaction := restrictLieFunctor_coaction H.incl hJin hJad V
  have hT₀ : T₀.coaction = T.coaction := restrictLieFunctor_coaction H.incl hJin hJad T
  have hD : D.coaction = ((tensorRight (finiteDualModule hB T) hB).obj V).coaction := by
    change (tensorProduct V₀ (finiteDualModule hB T₀) hB).coaction =
      (tensorProduct V (finiteDualModule hB T) hB).coaction
    rw [tensorProduct_coaction, tensorProduct_coaction, finiteDual_coaction, finiteDual_coaction,
      hV₀, hT₀]
    rfl
  let i := homAlongCoaction (rfl : S.coaction = S.coaction) hV₀.symm
  let j := homAlongCoaction (rfl : W.coaction = W.coaction) hD
  exact i.trans ((fullCompactHomEquiv hJ S V₀).symm.trans (e.trans (j.trans f)))

include hJ in
/-- Nonzero derived compact multiplicity supplies a nonzero rational
map from its finite exterior tensor coefficient. -/
theorem exists_zuckermanCompactTensorCoefficient
    (s : GKCoordinates.CompactRestriction K M)
    (hK : EnvelopingCoaction.PreservesBracket K.adjoint)
    (hKfull : Function.Surjective K.inclusion)
    (hAred : IsLinearlyReductive.{u} A) (hBred : IsLinearlyReductive.{u} B)
    (T : Representations.{u} K) [FiniteDimensional ℂ T.V] (V : Representations.{u} M)
    (n : ℕ) (f : T ⟶ (zuckermanDerived hK hM s.coordinate.toCoalgHom.toLinearMap n).obj V)
    (hf : f ≠ 0) :
    let W := relativeExteriorGKModule H M J hM hJad hB hJin hMd n
    let B₀ := ((restrictLieFunctor H.incl hJin hJad).obj ((restrictCompactFunctor s).obj T))
    let S := tensorProduct W B₀ hB
    letI := S.coaction
    letI := V.coaction
    ∃ q : Hom ℂ B S.V V.V, q ≠ 0 := by
  letI := enoughInjectives hM
  let T₀ := (restrictCompactFunctor s).obj T
  letI : FiniteDimensional ℂ T₀.V := inferInstanceAs (FiniteDimensional ℂ T.V)
  let R := (tensorRight (finiteDualModule hB T₀) hB).obj V
  let E := relativePairCochainComplex H M J hM hJad hB hJin hMd R hJ
  let e := zuckermanCompactHomIsoRelativeCohomology H M J hM hJad hB hJin hMd hJ hBred
    s hK hKfull hAred T V (InjectiveResolution.of V) n
  let a := e.hom f
  have ha : a ≠ 0 := fun hz ↦ hf (e.toLinearEquiv.injective (hz.trans (map_zero _).symm))
  have hX : ∃ x : E.X n, x ≠ 0 := by
    by_contra! hz
    haveI : Subsingleton (E.X n) := ⟨fun x y ↦ (hz x).trans (hz y).symm⟩
    have hE : E.ExactAt n :=
      HomologicalComplex.ExactAt.of_isZero (ModuleCat.isZero_of_subsingleton _)
    letI := ModuleCat.subsingleton_of_isZero hE.isZero_homology
    exact ha (Subsingleton.elim _ _)
  obtain ⟨x, hx⟩ := hX
  let j := relativePairCochainTensorHomEquiv H J hM hJad hB hJin hMd hJ T₀ V n
  exact ⟨j.symm x, fun h ↦ hx (j.symm.injective (h.trans (j.symm.map_zero).symm))⟩

/-- Relative cohomology with the dual of a finite compact coefficient is
finite-dimensional when the original coefficient has finite compact multiplicities. -/
theorem finite_relativePairCohomology_of_finiteCompactHom
    (T V : Representations.{u} M) [FiniteDimensional ℂ T.V]
    (hV : ∀ (S : Type u) [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
      (c : TauCeti.Comodule ℂ B S), letI := c; letI := V.coaction
        Module.Finite ℂ (Hom ℂ B S V.V)) (n : ℕ) :
    Module.Finite ℂ
      ((relativePairCochainComplex H M J hM hJad hB hJin hMd
        ((tensorRight (finiteDualModule hB T) hB).obj V) hJ).homology n) := by
  let C := (tensorRight (finiteDualModule hB T) hB).obj V
  let E := relativePairCochainComplex H M J hM hJad hB hJin hMd C hJ
  let R := restrictLieFunctor H.incl hJin hJad
  let W := relativeExteriorGKModule H M J hM hJad hB hJin hMd n
  let T₀ := R.obj T
  let V₀ := R.obj V
  let S := tensorProduct W T₀ hB
  letI : FiniteDimensional ℂ T₀.V := inferInstanceAs (FiniteDimensional ℂ T.V)
  letI : FiniteDimensional ℂ W.V :=
    inferInstanceAs (FiniteDimensional ℂ (⋀[ℂ]^n (k ⧸ H.toSubmodule)))
  letI : FiniteDimensional ℂ S.V :=
    inferInstanceAs (FiniteDimensional ℂ (W.V ⊗[ℂ] T₀.V))
  letI := S.coaction
  letI := V.coaction
  letI : Module.Finite ℂ (Hom ℂ B S.V V.V) := hV S.V S.coaction
  letI : Module.Finite ℂ (E.X n) :=
    Module.Finite.equiv (relativePairCochainTensorHomEquiv H J hM hJad hB hJin hMd hJ T V n)
  letI : Module.Finite ℂ (E.cycles n) :=
    Module.Finite.of_injective (E.iCycles n).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
  exact Module.Finite.of_surjective (E.homologyπ n).hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

include H J hJad hB hJin hMd hJ in
/-- Derived compact change preserves finite compact multiplicities on a
compact Lie algebra. -/
theorem finite_zuckermanCompactHom_of_finiteCompactHom
    (s : GKCoordinates.CompactRestriction K M)
    (hK : EnvelopingCoaction.PreservesBracket K.adjoint)
    (hKfull : Function.Surjective K.inclusion)
    (hAred : IsLinearlyReductive.{u} A) (hBred : IsLinearlyReductive.{u} B)
    (T : Representations.{u} K) [FiniteDimensional ℂ T.V] (V : Representations.{u} M)
    (hV : ∀ (S : Type u) [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
      (c : TauCeti.Comodule ℂ B S), letI := c; letI := V.coaction
        Module.Finite ℂ (Hom ℂ B S V.V)) (n : ℕ) :
    Module.Finite ℂ
      (T ⟶ (zuckermanDerived hK hM s.coordinate.toCoalgHom.toLinearMap n).obj V) := by
  letI := enoughInjectives hM
  let T₀ := (restrictCompactFunctor s).obj T
  letI : FiniteDimensional ℂ T₀.V := inferInstanceAs (FiniteDimensional ℂ T.V)
  let e := zuckermanCompactHomIsoRelativeCohomology H M J hM hJad hB hJin hMd hJ hBred
    s hK hKfull hAred T V (InjectiveResolution.of V) n
  letI := finite_relativePairCohomology_of_finiteCompactHom H J hM hJad hB hJin hMd hJ
    T₀ V hV n
  exact Module.Finite.equiv e.symm.toLinearEquiv

end ClassicalFPP.LieCochain

namespace ClassicalFPP.RationalComodule

universe u

/-- A single pair of basis vectors gives a nonzero joint eigenvector under
a rational tensor coefficient. The two eigenvalues add in each direction. -/
theorem exists_nonzero_jointEigen_tensor_image
    {B : Type u} [CommRing B] [HopfAlgebra ℂ B]
    {E F V : Type u} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup V] [Module ℂ V]
    [TauCeti.Comodule ℂ B E] [TauCeti.Comodule ℂ B F] [TauCeti.Comodule ℂ B V]
    {I ι κ : Type*} (b : Module.Basis ι ℂ E) (c : Module.Basis κ ℂ F)
    (t : I → AlgebraicGroupLieAlgebra ℂ B) (w : I → ι → ℂ) (z : I → κ → ℂ)
    (hw : ∀ a i, RationalComodule.lieAction (B := B) E (t a) (b i) = w a i • b i)
    (hz : ∀ a j, RationalComodule.lieAction (B := B) F (t a) (c j) = z a j • c j)
    (q : letI := tensor ℂ B E F; Hom ℂ B (E ⊗[ℂ] F) V)
    (hq : letI := tensor ℂ B E F; q ≠ 0) :
    letI := tensor ℂ B E F
    ∃ i j, q (b i ⊗ₜ[ℂ] c j) ≠ 0 ∧
      ∀ a, RationalComodule.lieAction (B := B) V (t a) (q (b i ⊗ₜ[ℂ] c j)) =
        (w a i + z a j) • q (b i ⊗ₜ[ℂ] c j) := by
  letI := tensor ℂ B E F
  have hn : ∃ i j, q (b i ⊗ₜ[ℂ] c j) ≠ 0 := by
    by_contra! h
    apply hq
    apply Hom.toLinearMap_injective
    apply (b.tensorProduct c).ext
    rintro ⟨i, j⟩
    rw [Module.Basis.tensorProduct_apply]
    exact (h i j).trans (LinearMap.zero_apply _).symm
  obtain ⟨i, j, h⟩ := hn
  refine ⟨i, j, h, ?_⟩
  intro a
  have e := differential_natural (t a) q (b i ⊗ₜ[ℂ] c j)
  change RationalComodule.lieAction (B := B) V (t a) (q (b i ⊗ₜ[ℂ] c j)) =
    q (RationalComodule.lieAction (B := B) (E ⊗[ℂ] F) (t a) (b i ⊗ₜ[ℂ] c j)) at e
  rw [e]
  have hsum : RationalComodule.lieAction (B := B) (E ⊗[ℂ] F) (t a) (b i ⊗ₜ[ℂ] c j) =
      (w a i + z a j) • (b i ⊗ₜ[ℂ] c j) := by
    change coactComponent (tangentFunctional B (t a)) (b i ⊗ₜ[ℂ] c j) =
      (w a i + z a j) • (b i ⊗ₜ[ℂ] c j)
    rw [differential_tensor (t a)]
    change RationalComodule.lieAction (B := B) E (t a) (b i) ⊗ₜ[ℂ] c j +
      b i ⊗ₜ[ℂ] RationalComodule.lieAction (B := B) F (t a) (c j) = _
    simp only [hw, hz, TensorProduct.smul_tmul', TensorProduct.tmul_smul, add_smul]
  rw [hsum, map_smul]

/-- A nonzero rational tensor coefficient sends a pair of grading
eigenvectors to a nonzero eigenvector of the sum of the two grades. -/
theorem exists_nonzero_eigen_tensor_image
    {B : Type u} [CommRing B] [HopfAlgebra ℂ B]
    {E F V : Type u} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B E] [TauCeti.Comodule ℂ B F]
    [TauCeti.Comodule ℂ B V]
    {ι κ : Type*} (b : Module.Basis ι ℂ E) (c : Module.Basis κ ℂ F)
    (t : AlgebraicGroupLieAlgebra ℂ B) (w : ι → ℂ) (z : κ → ℂ)
    (hw : ∀ i, RationalComodule.lieAction (B := B) E t (b i) = w i • b i)
    (hz : ∀ j, RationalComodule.lieAction (B := B) F t (c j) = z j • c j)
    (q : letI := tensor ℂ B E F; Hom ℂ B (E ⊗[ℂ] F) V)
    (hq : letI := tensor ℂ B E F; q ≠ 0) :
    letI := tensor ℂ B E F
    ∃ i j, q (b i ⊗ₜ[ℂ] c j) ≠ 0 ∧
      RationalComodule.lieAction (B := B) V t (q (b i ⊗ₜ[ℂ] c j)) =
        (w i + z j) • q (b i ⊗ₜ[ℂ] c j) := by
  obtain ⟨i, j, hn, he⟩ := exists_nonzero_jointEigen_tensor_image b c (fun _ : Unit ↦ t)
    (fun _ ↦ w) (fun _ ↦ z) (fun _ ↦ hw) (fun _ ↦ hz) q hq
  exact ⟨i, j, hn, he ()⟩

end ClassicalFPP.RationalComodule
