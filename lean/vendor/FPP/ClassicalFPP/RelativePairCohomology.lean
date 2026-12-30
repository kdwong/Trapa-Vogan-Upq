import ClassicalFPP.RelativePairResolution
import ClassicalFPP.ResolutionExt
import ClassicalFPP.RelativeProjectedBoundary

noncomputable section

open CategoryTheory TauCeti.Comodule

namespace ClassicalFPP.LieCochain

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : RationalComodule.AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (Y : Representations.{u} P)

local notation "Z" => relativeExteriorGKModule H P Q hP hi hB hinc hder
local notation "X" => relativeInducedPair H P Q hP hi hB hinc hder
local notation "K" => relativePairComplex H P Q hP hi hB hinc hder
local notation "D" => relativePairBoundary H P Q hP hi hB hinc hder
local notation "C" => relativePairCochain H P Q hP hi hB hinc hder
local notation "q" => H.toSubmodule.mkQ

private abbrev ExteriorHom (n : ℕ) := by
  letI := (Z n).coaction
  letI := Y.coaction
  exact Hom ℂ B (Z n).V Y.V

private def exteriorHomToCochain (n : ℕ) :
    ExteriorHom H P Q hP hi hB hinc hder Y n →ₗ[ℂ] Cochain g Y.V n := by
  letI := (Z n).coaction
  letI := Y.coaction
  exact { toFun := fun f ↦ f.toLinearMap.compAlternatingMap ((exteriorPower.ιMulti ℂ n).compLinearMap q)
          map_add' := fun _ _ ↦ AlternatingMap.ext fun _ ↦ rfl
          map_smul' := fun _ _ ↦ AlternatingMap.ext fun _ ↦ rfl }

local notation "eval" => exteriorHomToCochain H P Q hP hi hB hinc hder Y

private theorem exteriorHomToCochain_injective (n : ℕ) : Function.Injective (eval n) := by
  let _ := (Z n).coaction
  let _ := Y.coaction
  intro f f' e
  apply Hom.ext
  intro w
  have he : f.toLinearMap = f'.toLinearMap := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    choose x hx using fun i ↦ H.toSubmodule.mkQ_surjective (v i)
    have hv : (fun i ↦ q (x i)) = v := funext hx
    have he := congrArg (fun a : Cochain g Y.V n ↦ a x) e
    change f (exteriorPower.ιMulti ℂ n (fun i ↦ q (x i))) =
      f' (exteriorPower.ιMulti ℂ n (fun i ↦ q (x i))) at he
    rw [hv] at he
    exact he
  exact LinearMap.congr_fun he w

/-- The relative algebraic cochains are the pullbacks of colinear maps on the exterior
powers of the quotient by the compact Lie algebra. -/
def relativePairCochains (n : ℕ) : Submodule ℂ (Cochain g Y.V n) :=
  LinearMap.range (eval n)

local notation "Rel" => relativePairCochains H P Q hP hi hB hinc hder Y
/-- Colinear maps out of the quotient exterior power are the relative cochains. -/
def relativePairCochainHomEquiv (n : ℕ) :
    ExteriorHom H P Q hP hi hB hinc hder Y n ≃ₗ[ℂ] Rel n :=
  LinearEquiv.ofInjective (eval n) (exteriorHomToCochain_injective H P Q hP hi hB hinc hder Y n)

/-- A relative cochain is determined by its values on arguments lifted from the quotient. -/
theorem relativePairCochain_ext_of_section {n : ℕ}
    (s : (g ⧸ H.toSubmodule) →ₗ[ℂ] g) (hs : ∀ x, q (s x) = x)
    {f f' : Rel n} (h : ∀ v : Fin n → g ⧸ H.toSubmodule,
      f.val (fun i ↦ s (v i)) = f'.val (fun i ↦ s (v i))) : f = f' := by
  obtain ⟨F, rfl⟩ := (relativePairCochainHomEquiv H P Q hP hi hB hinc hder Y n).surjective f
  obtain ⟨F', rfl⟩ := (relativePairCochainHomEquiv H P Q hP hi hB hinc hder Y n).surjective f'
  apply Subtype.ext
  apply AlternatingMap.ext
  intro v
  let w : Fin n → g ⧸ H.toSubmodule := fun i ↦ q (v i)
  have he : (fun i ↦ q (s (w i))) = w := funext fun i ↦ hs (w i)
  let _ := (Z n).coaction
  let _ := Y.coaction
  have h' := h w
  change F.toLinearMap (exteriorPower.ιMulti ℂ n (fun i ↦ q (s (w i)))) =
    F'.toLinearMap (exteriorPower.ιMulti ℂ n (fun i ↦ q (s (w i)))) at h'
  rwa [he] at h'

variable (hQ : Function.Surjective Q.inclusion)

/-- Maps from the standard relative term correspond to the relative algebraic cochains. -/
def relativePairCochainEquiv (n : ℕ) : (X n ⟶ Y) ≃ₗ[ℂ] Rel n :=
  (RationalInduction.pairInducedHomEquiv H P Q (Z n) hP hi hinc hder Y hQ).trans
    (relativePairCochainHomEquiv H P Q hP hi hB hinc hder Y n)

local notation "e" => relativePairCochainEquiv H P Q hP hi hB hinc hder Y hQ

@[simp] theorem relativePairCochainEquiv_val (n : ℕ) (F : X n ⟶ Y) :
    (e n F).val = C F := by
  apply AlternatingMap.ext
  intro v
  rw [relativePairCochain_apply]
  rfl

private abbrev pairBracket : g →ₗ[ℂ] g →ₗ[ℂ] g := (LieAlgebra.ad ℂ g).toLinearMap
local notation "dCE" => differential Y.action.toLinearMap pairBracket

/-- The Chevalley–Eilenberg differential restricts to the relative algebraic cochains. -/
def relativePairCochainDifferential (n : ℕ) : Rel n →ₗ[ℂ] Rel (n + 1) :=
  ((dCE n).comp (Rel n).subtype).codRestrict (Rel (n + 1)) (by
    intro f
    obtain ⟨F, rfl⟩ := (e n).surjective f
    have he := relativePairCochainEquiv_val H P Q hP hi hB hinc hder Y hQ
    change dCE n (e n F).val ∈ Rel (n + 1)
    rw [he, ← relativePairCochain_boundary, ← he]
    exact (e (n + 1) (D n ≫ F)).property)

local notation "dRel" => relativePairCochainDifferential H P Q hP hi hB hinc hder Y hQ

/-- On arguments lifted from a section of the Lie algebra quotient, the actual
relative cochain differential is the differential for the projected bracket. -/
theorem relativePairCochain_projected_differential
    (s : (g ⧸ H.toSubmodule) →ₗ[ℂ] g) (hs : ∀ x, q (s x) = x)
    (n : ℕ) (f : ExteriorHom H P Q hP hi hB hinc hder Y n)
    (v : Fin (n + 1) → g ⧸ H.toSubmodule) :
    letI := (Z n).coaction
    letI := Y.coaction
    (dRel n (relativePairCochainHomEquiv H P Q hP hi hB hinc hder Y n f)).val
        (fun i ↦ s (v i)) =
      differential (Y.action.toLinearMap.comp s) (projectedBracket q s pairBracket) n
        (f.toLinearMap.compAlternatingMap (exteriorPower.ιMulti ℂ n)) v := by
  let _ := (Z n).coaction
  let _ := Y.coaction
  let a : Cochain (g ⧸ H.toSubmodule) Y.V n :=
    f.toLinearMap.compAlternatingMap (exteriorPower.ιMulti ℂ n)
  change dCE n (a.compLinearMap q) (fun i ↦ s (v i)) = _
  exact differential_projected_apply q s pairBracket Y.action.toLinearMap
    (fun x y ↦ (lie_skew y x).symm) hs n a v


theorem relativePairCochainEquiv_comp (n : ℕ) (F : X n ⟶ Y) :
    dRel n (e n F) = e (n + 1) (D n ≫ F) := by
  apply Subtype.ext
  change dCE n (e n F).val = (e (n + 1) (D n ≫ F)).val
  rw [relativePairCochainEquiv_val, relativePairCochainEquiv_val, relativePairCochain_boundary]

/-- The relative Chevalley–Eilenberg cochain complex with algebraic pair coefficients. -/
def relativePairCochainComplex : CochainComplex (ModuleCat ℂ) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of ℂ (Rel n)) (fun n ↦ ModuleCat.ofHom (dRel n)) (by
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    obtain ⟨F, rfl⟩ := (e n).surjective f
    change dRel (n + 1) (dRel n (e n F)) = 0
    rw [relativePairCochainEquiv_comp, relativePairCochainEquiv_comp, ← Category.assoc]
    have hd (i : ℕ) : (K).d (i + 1) i = D i := ChainComplex.of_d X D i
    have hz : D (n + 1) ≫ D n = 0 := by
      rw [← hd, ← hd]
      exact (K).d_comp_d _ _ _
    rw [hz, Limits.zero_comp, map_zero])

/-- Applying equivariant Hom to the standard resolution gives the relative cochain complex. -/
def relativePairCochainComplexIso :
    (K).linearYonedaObj ℂ Y ≅ relativePairCochainComplex H P Q hP hi hB hinc hder Y hQ := by
  refine HomologicalComplex.Hom.isoOfComponents (fun n ↦ (e n).toModuleIso) ?_
  intro i j hij
  obtain rfl : i + 1 = j := hij
  have hd : (relativePairCochainComplex H P Q hP hi hB hinc hder Y hQ).d i (i + 1) =
      ModuleCat.ofHom (dRel i) :=
    CochainComplex.of_d (fun n ↦ ModuleCat.of ℂ (Rel n)) (fun n ↦ ModuleCat.ofHom (dRel n)) i
  rw [hd, ChainComplex.linearYonedaObj_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro F
  change X i ⟶ Y at F
  change dRel i (e i F) = e (i + 1) ((K).d (i + 1) i ≫ F)
  rw [show (K).d (i + 1) i = D i from ChainComplex.of_d X D i]
  exact relativePairCochainEquiv_comp H P Q hP hi hB hinc hder Y hQ i F

/-- Relative cohomology computes Ext from the trivial algebraic joint module. -/
def relativePairCohomologyIsoExt [EnoughProjectives (Representations.{u} P)]
    (hred : RationalComodule.IsLinearlyReductive.{u} B) (n : ℕ) :
    ((Ext ℂ (Representations.{u} P) n).obj (Opposite.op (relativePairTrivial P))).obj Y ≅
      (relativePairCochainComplex H P Q hP hi hB hinc hder Y hQ).homology n :=
  (relativePairProjectiveResolution H P Q hP hi hB hinc hder hQ hred).isoExt n Y ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (relativePairCochainComplexIso H P Q hP hi hB hinc hder Y hQ)

/-- The relative cohomology is the derived-category Ext group from the trivial module. -/
def relativePairCohomologyIsoDerivedExt [HasExt.{u} (Representations.{u} P)]
    (hred : RationalComodule.IsLinearlyReductive.{u} B) (n : ℕ) :
    (relativePairCochainComplex H P Q hP hi hB hinc hder Y hQ).homology n ≅
      ModuleCat.of ℂ (Abelian.Ext (relativePairTrivial P) Y n) :=
  (HomologicalComplex.homologyMapIso (relativePairCochainComplexIso H P Q hP hi hB hinc hder Y hQ) n).symm ≪≫
    projectiveHomologyIsoExt (relativePairProjectiveResolution H P Q hP hi hB hinc hder hQ hred) Y n

end ClassicalFPP.LieCochain
