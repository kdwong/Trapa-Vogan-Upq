import ClassicalFPP.SectionFourParabolicMatrixRho
import ClassicalFPP.SectionFourParabolicMatrixCharacter
import ClassicalFPP.ParabolicLeviDerivedCharacter

/-! A matrix infinitesimal character on the derived algebra of its own reductive Levi. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] ProperThetaStableParabolic.leviDerived_isKilling
  ProperThetaStableParabolic.leviDerivedCartan_isCartan

/-- Addition of the zero Lie algebra does not change an actual Lie equivalence. -/
def lieEquivProdBot {L G : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieRing G] [LieAlgebra ℂ G] (e : L ≃ₗ⁅ℂ⁆ G) :
    (L × (⊥ : LieSubalgebra ℂ L)) ≃ₗ⁅ℂ⁆ G where
  toFun x := e x.1
  invFun y := (e.symm y, 0)
  left_inv x := Prod.ext (e.symm_apply_apply x.1)
    (Subtype.ext (show x.2.val = 0 from x.2.property).symm)
  right_inv y := e.apply_symm_apply y
  map_add' x y := e.map_add x.1 y.1
  map_smul' z x := e.map_smul z x.1
  map_lie' {x y} := e.map_lie x.1 y.1

universe a g
variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B) (n : ℕ)
  (e : Q.l ≃ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ)
  (r : Q.C.h ≃ₗ⁅ℂ⁆ matrixDiagonalLie n)
  (hr : (matrixDiagonalLie n).incl.comp r.toLieHom =
    e.toLieHom.comp (LieSubalgebra.inclusion Q.cartan_le_levi))

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "j" => LieSubalgebra.inclusion Q.cartan_le_levi
local notation "E" => lieEquivProdBot e.symm

include hr

private theorem wholeMatrix_square :
    (matrixDiagonalLie n).incl.comp r.toLieHom =
      ((LieHom.fst ℂ _ _).comp (E).symm.toLieHom).comp (j) := hr

private theorem wholeMatrix_cartanSection :
    productMatrixCartanInclusion Q n (E) r.toLieHom (wholeMatrix_square Q n e r hr) =
      r.symm.toLieHom := by
  apply LieHom.ext
  intro H
  apply r.injective
  have he := DFunLike.congr_fun
    (productMatrixCartanInclusion_projection Q n (E) r.toLieHom (wholeMatrix_square Q n e r hr)) H
  exact he.trans (r.apply_symm_apply H).symm

/-- The lower-matrix half-sum is the actual Levi half-sum under a full
Lie and Cartan equivalence preserving the positive subalgebras. -/
theorem wholeMatrix_rhoL
    (hNi : ∀ x : matrixLowerStrictLie n, e.symm x.val ∈ Q.leviPositiveRootSubalgebra)
    (hNr : ∀ x : Q.leviPositiveRootSubalgebra, e (x : Q.l) ∈ matrixLowerStrictLie n)
    (H : Q.C.h) :
    Q.rhoL H = matrixRowWeight n (fun i ↦ -matrixStandardRho n i) (r H) := by
  have hi : ∀ x : matrixLowerStrictLie n,
      ((E).toLieHom.comp (LieHom.inl ℂ _ _)) x.val ∈ Q.leviPositiveRootSubalgebra := hNi
  have hp : ∀ x : Q.leviPositiveRootSubalgebra,
      ((LieHom.fst ℂ _ _).comp (E).symm.toLieHom) (x : Q.l) ∈ matrixLowerStrictLie n := hNr
  have h := productMatrix_rhoL Q n (E) r.toLieHom (wholeMatrix_square Q n e r hr) hi hp (r H)
  rw [wholeMatrix_cartanSection Q n e r hr] at h
  change Q.rhoL (r.symm (r H)) = _ at h
  rw [r.symm_apply_apply] at h
  exact h

omit hr in
/-- Transport of the actual lower Cartan projection to the full reductive Levi. -/
def wholeMatrixLeviProjection
    (π : Subalgebra.center ℂ (U (Matrix (Fin n) (Fin n) ℂ)) →ₐ[ℂ] U (matrixDiagonalLie n)) :
    Subalgebra.center ℂ (U Q.l) →ₐ[ℂ] U Q.C.h :=
  (Umap r.symm.toLieHom).comp (π.comp (envelopingCenterMapOfLieEquiv e))

theorem wholeMatrixLeviProjection_congruence
    (hNi : ∀ x : matrixLowerStrictLie n, e.symm x.val ∈ Q.leviPositiveRootSubalgebra)
    (π : Subalgebra.center ℂ (U (Matrix (Fin n) (Fin n) ℂ)) →ₐ[ℂ] U (matrixDiagonalLie n))
    (hπ : IsMatrixLowerCartanProjection n π)
    (z : Subalgebra.center ℂ (U Q.l)) :
    z.val - Umap (j) (wholeMatrixLeviProjection Q n e r π z) ∈
      Submodule.span ℂ {u : U Q.l | ∃ (x : Q.leviPositiveRootSubalgebra) (v : U Q.l),
        u = ι ℂ (x : Q.l) * v} := by
  have hi : e.symm.toLieHom.comp (matrixDiagonalLie n).incl =
      (j).comp r.symm.toLieHom := by
    apply LieHom.ext
    intro H
    apply e.injective
    have h := DFunLike.congr_fun hr (r.symm H)
    change (r (r.symm H)).val = e ((j) (r.symm H)) at h
    rw [r.apply_symm_apply] at h
    exact (e.apply_symm_apply H.val).trans h
  have he : (Umap e.symm.toLieHom).comp (Umap e.toLieHom) = AlgHom.id ℂ (U Q.l) := by
    rw [← TauCeti.UniversalEnvelopingAlgebra.map_comp]
    have hh : e.symm.toLieHom.comp e.toLieHom = LieHom.id := by
      apply LieHom.ext
      exact e.symm_apply_apply
    rw [hh, TauCeti.UniversalEnvelopingAlgebra.map_id]
  have hs : (Umap e.symm.toLieHom).comp (Umap (matrixDiagonalLie n).incl) =
      (Umap (j)).comp (Umap r.symm.toLieHom) := by
    rw [← TauCeti.UniversalEnvelopingAlgebra.map_comp,
      ← TauCeti.UniversalEnvelopingAlgebra.map_comp, hi]
  have hm := envelopingMap_mem_positive_left_span e.symm.toLieHom
    (matrixLowerStrictLie n) Q.leviPositiveRootSubalgebra hNi
    (hπ (envelopingCenterMapOfLieEquiv e z))
  change Umap e.symm.toLieHom (Umap e.toLieHom z.val -
    Umap (matrixDiagonalLie n).incl (π (envelopingCenterMapOfLieEquiv e z))) ∈ _ at hm
  rw [map_sub, show Umap e.symm.toLieHom (Umap e.toLieHom z.val) = z.val from
    DFunLike.congr_fun he z.val, show Umap e.symm.toLieHom
      (Umap (matrixDiagonalLie n).incl (π (envelopingCenterMapOfLieEquiv e z))) =
    Umap (j) (Umap r.symm.toLieHom (π (envelopingCenterMapOfLieEquiv e z))) from
      DFunLike.congr_fun hs (π (envelopingCenterMapOfLieEquiv e z))] at hm
  exact hm

/-- The transported evaluation retains the exact shifted matrix parameter,
including its scalar central coordinate. -/
theorem wholeMatrix_cartanEvaluation
    (hNi : ∀ x : matrixLowerStrictLie n, e.symm x.val ∈ Q.leviPositiveRootSubalgebra)
    (hNr : ∀ x : Q.leviPositiveRootSubalgebra, e (x : Q.l) ∈ matrixLowerStrictLie n)
    (Λ : Fin n → ℂ) :
    (cartanEnvelopingEvaluation ((matrixRowWeight n Λ).comp r.toLinearMap + Q.rhoL)).comp
        (Umap r.symm.toLieHom) =
      matrixCartanEvaluation n (fun i ↦ Λ i - matrixStandardRho n i) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro H
  change cartanEnvelopingEvaluation _ (Umap r.symm.toLieHom (ι ℂ H)) =
    matrixCartanEvaluation n _ (ι ℂ H)
  rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, cartanEnvelopingEvaluation_ι]
  rw [matrixCartanEvaluation, lift_ι_apply]
  change matrixRowWeight n Λ (r (r.symm H)) + Q.rhoL (r.symm H) = _
  rw [wholeMatrix_rhoL Q n e r hr hNi hNr, r.apply_symm_apply]
  change (∑ i, Λ i * H.val i i) + (∑ i, -matrixStandardRho n i * H.val i i) =
    ∑ i, (Λ i - matrixStandardRho n i) * H.val i i
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- An ordinary matrix central character is the genuine reductive Levi
character of the same parameter under the actual full equivalences. -/
theorem wholeMatrix_hasInfinitesimalCharacter
    (hNi : ∀ x : matrixLowerStrictLie n, e.symm x.val ∈ Q.leviPositiveRootSubalgebra)
    (hNr : ∀ x : Q.leviPositiveRootSubalgebra, e (x : Q.l) ∈ matrixLowerStrictLie n)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (d : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V) (Λ : Fin n → ℂ)
    (π : Subalgebra.center ℂ (U (Matrix (Fin n) (Fin n) ℂ)) →ₐ[ℂ] U (matrixDiagonalLie n))
    (hχ : HasInfinitesimalCharacter d
      ((matrixCartanEvaluation n (fun i ↦ Λ i - matrixStandardRho n i)).comp π)) :
    HasInfinitesimalCharacter (d.comp e.toLieHom)
      ((cartanEnvelopingEvaluation ((matrixRowWeight n Λ).comp r.toLinearMap + Q.rhoL)).comp
        (wholeMatrixLeviProjection Q n e r π)) := by
  have h := hχ.comp_lieEquiv e
  have he : (cartanEnvelopingEvaluation
      ((matrixRowWeight n Λ).comp r.toLinearMap + Q.rhoL)).comp
        (wholeMatrixLeviProjection Q n e r π) =
      ((matrixCartanEvaluation n (fun i ↦ Λ i - matrixStandardRho n i)).comp π).comp
        (envelopingCenterMapOfLieEquiv e) := by
    rw [wholeMatrixLeviProjection, ← AlgHom.comp_assoc,
      wholeMatrix_cartanEvaluation Q n e r hr hNi hNr, AlgHom.comp_assoc]
  rwa [← he] at h

/-- The matrix character restricts to the Harish--Chandra character of
this Levi's own semisimple derived algebra, and to the same full center.
No character of an additional direct factor is used. -/
theorem wholeMatrix_derivedCharacter_and_center
    (hNi : ∀ x : matrixLowerStrictLie n, e.symm x.val ∈ Q.leviPositiveRootSubalgebra)
    (hNr : ∀ x : Q.leviPositiveRootSubalgebra, e (x : Q.l) ∈ matrixLowerStrictLie n)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (d : Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V) (Λ : Fin n → ℂ)
    (π : Subalgebra.center ℂ (U (Matrix (Fin n) (Fin n) ℂ)) →ₐ[ℂ] U (matrixDiagonalLie n))
    (hπ : IsMatrixLowerCartanProjection n π)
    (hχ : HasInfinitesimalCharacter d
      ((matrixCartanEvaluation n (fun i ↦ Λ i - matrixStandardRho n i)).comp π)) :
    HasInfinitesimalCharacter
      ((d.comp e.toLieHom).comp Q.leviDerived.incl)
      (Q.leviDerivedPositiveCartan.centralCharacter
        (((matrixRowWeight n Λ).comp r.toLinearMap).comp
          Q.leviDerivedCartanInclusion.toLinearMap)) ∧
    ∀ (x : Q.leviCenter) (v : V), (d.comp e.toLieHom) (x : Q.l) v =
      (matrixRowWeight n Λ) (r (Q.leviCenterCartanInclusion x)) • v := by
  have h := wholeMatrix_hasInfinitesimalCharacter Q n e r hr hNi hNr d Λ π hχ
  have hp := wholeMatrixLeviProjection_congruence Q n e r hr hNi π hπ
  exact ⟨Q.derived_hasInfinitesimalCharacter (d.comp e.toLieHom)
      ((matrixRowWeight n Λ).comp r.toLinearMap) (wholeMatrixLeviProjection Q n e r π) hp h,
    Q.leviCenter_acts_by_parameter (d.comp e.toLieHom)
      ((matrixRowWeight n Λ).comp r.toLinearMap) (wholeMatrixLeviProjection Q n e r π) hp h⟩

end ClassicalFPP.SectionFour
