import ClassicalFPP.RationalCofreeInclusion
import ClassicalFPP.InducingFibreTwists
import ClassicalFPP.LieRestrictionTensor
import ClassicalFPP.OrdinaryInductionEvaluation
import ClassicalFPP.OrdinaryCompactPBW

/-! Uniqueness of compact intertwiners with a prescribed value in the
inducing coefficient of ordinary induction. -/

noncomputable section

open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

attribute [local instance] LieRing.ofAssociativeRing

universe u

section CofreeEvaluation

variable {A B g l : Type u} [CommRing A] [Bialgebra ℂ A] [CommRing B] [Bialgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B l} [Q.Presentation]
  {H X : Type u} [AddCommGroup H] [Module ℂ H] [AddCommGroup X] [Module ℂ X]
  (W : Representations.{u} Q) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (σ : g →ₗ⁅ℂ⁆ Module.End ℂ H) (e : H →ₗ[ℂ] W.V) (r : A →ₗ[ℂ] B)

local notation "M" => RationalAdjunction.module (P := P) W hP σ e r
local notation "i" => RationalAdjunction.cofreeInclusion (P := P) W hP σ e r
local notation "c" => (cofreeCounit (B := A) (H := H)).comp (i)

/-- The coefficient before applying the inducing evaluation intertwines
the full ambient Lie action. -/
theorem RationalAdjunction.coefficient_action (Y : g) (x : (M).V) :
    (c) ((M).action Y x) = σ Y ((c) x) := by
  change cofreeCounit ((i) ((M).action Y x)) = σ Y (cofreeCounit ((i) x))
  rw [RationalAdjunction.cofreeInclusion_action, CofreeLieAction.counit_intertwines]

/-- On a compact intertwiner, vanishing of the cofree counit implies
vanishing of the intertwiner. -/
theorem RationalAdjunction.compactMap_eq_zero_of_cofreeCounit
    (dX : TauCeti.Comodule ℂ A X) (f : X →ₗ[ℂ] (M).V)
    (hf : ∀ x, f.rTensor A (dX.coact x) = (M).coact (f x))
    (he : ∀ x, (c) (f x) = 0) : f = 0 := by
  have hz : ((c).comp f) = 0 := LinearMap.ext he
  apply LinearMap.ext
  intro x
  apply RationalAdjunction.cofreeInclusion_injective (P := P) W hP σ e r
  rw [LinearMap.zero_apply, map_zero]
  have h := congrArg ((cofreeCounit (B := A) (H := H)).rTensor A)
    (RationalAdjunction.cofreeInclusion_coaction (P := P) W hP σ e r (f x))
  rw [cofreeCounit_coact, ← LinearMap.rTensor_comp_apply, ← hf,
    ← LinearMap.rTensor_comp_apply, hz] at h
  simpa using h.symm

end CofreeEvaluation

end ClassicalFPP

namespace ClassicalFPP.OrdinaryInduction

open ModuleCat

attribute [local instance] LieRing.ofAssociativeRing

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ

section EnvelopingEvaluation

variable {g k V W : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing k] [LieAlgebra ℂ k]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- An intertwiner for the compact Lie algebra into enveloping
coinduction is determined by its value at the enveloping unit whenever
the compact and parabolic Lie algebras span the ambient Lie algebra. -/
theorem coinduced_compactMap_eq_zero_of_counit
    (p : LieSubalgebra ℂ g) (i : k →ₗ⁅ℂ⁆ g)
    (hspan : p.toSubmodule ⊔ i.range.toSubmodule = ⊤)
    (b : k →ₗ⁅ℂ⁆ Module.End ℂ V) (d : p →ₗ⁅ℂ⁆ Module.End ℂ W)
    (F : V →ₗ[ℂ] envelopingCoinduced p d)
    (hF : ∀ X v, F (b X v) = EnvelopingCoinduction.action p d (i X) (F v))
    (hz : ∀ v, EnvelopingCoinduction.counit p d (F v) = 0) : F = 0 := by
  let H := envelopingCoinduced p d
  let σ : U g →ₐ[ℂ] Module.End ℂ H := Algebra.lsmul ℂ ℂ H
  have he (u : U k) (v : V) : F (ρ b u v) = σ (inc i u) (F v) := by
    induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
    | «ι» X =>
      rw [map_ι, UniversalEnvelopingAlgebra.lift_ι_apply]
      exact hF X v
    | algebraMap c => rw [(inc i).commutes, σ.commutes, (ρ b).commutes]; exact F.map_smul c v
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
    | mul u v hu hv => simp only [map_mul, Module.End.mul_apply, hu, hv]
  let _ := Module.compHom W (ρ d).toRingHom
  have hK (y : U i.range) (v : V) : F v (inc i.range.incl y) = 0 := by
    obtain ⟨y₀, rfl⟩ := map_surjective_of_surjective ℂ i.rangeRestrict i.surjective_rangeRestrict y
    have hy : inc i.range.incl (inc i.rangeRestrict y₀) = inc i y₀ := by
      rw [← AlgHom.comp_apply, ← map_comp]
      rfl
    have h := congrArg (fun f : H ↦ f (1 : U g)) (he y₀ v)
    change EnvelopingCoinduction.counit p d (F (ρ b y₀ v)) = F v (1 * inc i y₀) at h
    rw [hz, one_mul] at h
    rw [hy]
    exact h.symm
  apply LinearMap.ext
  intro v
  apply CoextendScalars.ext
  apply LinearMap.ext
  intro u
  change U g at u
  change F v u = 0
  have hu : u ∈ Submodule.span ℂ (Set.range fun xy : U p × U i.range ↦
      inc p.incl xy.1 * inc i.range.incl xy.2) := by
    rw [enveloping_products_span_of_sup_eq_top p i.range hspan]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨⟨x, y⟩, rfl⟩
    rw [EnvelopingCoinduction.eval_mul, hK, map_zero]
  · exact (CoextendScalars.equiv (inc p.incl).toRingHom (ModuleCat.of (U p) W) (F v)).map_zero
  · intro x y _ _ hx hy
    have he' := (CoextendScalars.equiv (inc p.incl).toRingHom (ModuleCat.of (U p) W) (F v)).map_add x y
    change F v (x + y) = F v x + F v y at he'
    rw [he', hx, hy, add_zero]
  · intro c y _ hy
    change F v (algebraMap ℂ (U g) c * y) = 0
    have he' := EnvelopingCoinduction.eval_mul p d (F v) (algebraMap ℂ (U p) c) y
    rw [(inc p.incl).commutes, (ρ d).commutes] at he'
    rw [he', hy, map_zero]

end EnvelopingEvaluation

namespace NormalizedData

open ClassicalFPP.SectionFour

universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} L)

local notation "W" => pairCharacterTwist χ (N.inflationFunctor.obj Z)
local notation "D" => N.parabolicData.parabolic
local notation "P₀" => N.parabolicData.ambientPair
local notation "h₀" => N.parabolicData.ambient_bracket
local notation "M" => (RationalCoinduction.lieCoinductionFunctor (D) (P₀)
    N.parabolicData.parabolicPair (h₀) N.parabolicData.parabolic_adjoint
    N.parabolicData.parabolic_inclusion).obj (W)
local notation "r" => N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
local notation "S" => (M).zuckermanModule (P := P) hP (r)
local notation "d" => EnvelopingCoinduction.action (D) (W).action
local notation "e" => EnvelopingCoinduction.counit (D) (W).action


/-- A continuous parameter trivial on the compact inducing group leaves
the compact coaction of the inducing representation unchanged. -/
theorem parameterFibre_coaction_eq (hχ : (χ.value : B) = 1) :
    (W).coaction = Z.coaction := by
  exact eq_of_heq (fibre_coaction (P := L) (Q := N.parabolicData.parabolicPair)
    N.parabolicData.projection N.parabolicData.projection_inclusion
    N.parabolicData.projection_adjoint N.halfDensity χ N.compact_trivial hχ Z)

/-- An intertwiner from a rational compact type to normalized ordinary
induction vanishes if its evaluation in the inducing coefficient does.
The hypothesis on tangent spaces holds for the ordinary real parabolics
in the moving-sign case. -/
theorem parameterEvaluation_compactMap_eq_zero
    (hspan : (D).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    {V : Type u} [AddCommGroup V] [Module ℂ V] [dV : TauCeti.Comodule ℂ A V]
    (j : letI := (S).coaction; Hom ℂ A V (S).V)
    (hz : ∀ v, N.parameterEvaluation hP χ Z (j v) = 0) :
    letI := (S).coaction; j.toLinearMap = 0 := by
  let _ := (S).coaction
  let e₁ := (M).zuckermanCounit (P := P) hP (r)
  let H := envelopingCoinduced (D) (W).action
  let E : (M).V →ₗ[ℂ] H := cofreeCounit.comp
    (RationalAdjunction.cofreeInclusion (P := P₀) (W) (h₀) (d) (e) LinearMap.id)
  let j₀ := e₁.comp j.toLinearMap
  let F := E.comp j₀
  have he₁ := ((M).isZuckerman_zuckermanModule (P := P) hP (r)).1
  have hF (X : AlgebraicGroupLieAlgebra ℂ A) (v : V) :
      F (RationalComodule.lieAction (B := A) V X v) = (d) (P.inclusion X) (F v) := by
    have hj : (S).action (P.inclusion X) (j v) =
        j (RationalComodule.lieAction (B := A) V X v) := by
      rw [(S).differential]
      exact RationalComodule.differential_natural X j v
    have hact : e₁ ((S).action (P.inclusion X) (j v)) =
        (M).action (P.inclusion X) (j₀ v) := he₁.1 (P.inclusion X) (j v)
    calc
      F (RationalComodule.lieAction (B := A) V X v) =
          E (e₁ ((S).action (P.inclusion X) (j v))) := congrArg (E ∘ e₁) hj.symm
      _ = E ((M).action (P.inclusion X) (j₀ v)) := congrArg E hact
      _ = _ := RationalAdjunction.coefficient_action (P := P₀) (W) (h₀) (d) (e)
        LinearMap.id (P.inclusion X) (j₀ v)
  have hzF (v : V) : (e) (F v) = 0 := hz v
  have hzero := coinduced_compactMap_eq_zero_of_counit (D) P.inclusion hspan
    (RationalComodule.lieAction (B := A) V) (W).action F hF hzF
  let dV₀ : TauCeti.Comodule ℂ B V := Corestrict N.parabolicData.compact.coordinate.toCoalgHom
  have hj₀ (v : V) : j₀.rTensor B (dV₀.coact v) = (M).coact (j₀ v) := by
    have hj := j.map_coact_apply v
    have hm := LinearMap.congr_fun he₁.2 (j v)
    change j.toLinearMap.rTensor A (dV.coact v) = (S).coact (j v) at hj
    change (M).coact (j₀ v) = TensorProduct.map e₁ (r) ((S).coact (j v)) at hm
    calc
      j₀.rTensor B (dV₀.coact v) = TensorProduct.map j₀ (r) (dV.coact v) := by
        change j₀.rTensor B (TensorProduct.map LinearMap.id (r) (dV.coact v)) = _
        rw [LinearMap.rTensor_map, LinearMap.comp_id]
      _ = TensorProduct.map e₁ (r) (j.toLinearMap.rTensor A (dV.coact v)) := by
        exact (LinearMap.map_rTensor (S).V e₁ (r) j.toLinearMap (dV.coact v)).symm
      _ = (M).coact (j₀ v) := (congrArg (TensorProduct.map e₁ (r)) hj).trans hm.symm
  have h₁ := RationalAdjunction.compactMap_eq_zero_of_cofreeCounit (P := P₀)
    (W) (h₀) (d) (e) LinearMap.id dV₀ j₀ hj₀ (fun v ↦ LinearMap.congr_fun hzero v)
  apply RationalAdjunction.compactMap_eq_zero_of_cofreeCounit (P := P)
    (M) hP (M).action LinearMap.id (r) dV j.toLinearMap
  · exact j.map_coact_apply
  · intro v
    exact LinearMap.congr_fun h₁ v

/-- Fibre evaluation is equivariant for the restricted compact group
and the parabolic Lie algebra, with the actual normalized inducing
action on the target. -/
theorem parameterEvaluation_intertwinesRestriction :
    Representations.IntertwinesRestriction (D).incl (r) (S) (W) (N.parameterEvaluation hP χ Z) := by
  let e₁ : (S).V →ₗ[ℂ] (M).V := (M).zuckermanCounit hP (r)
  let e₂ : (M).V →ₗ[ℂ] (W).V := RationalAdjunction.counit (P := P₀) (W) (h₀) (d) (e) LinearMap.id
  have he₁ := ((M).isZuckerman_zuckermanModule (P := P) hP (r)).1
  have he₂ := RationalAdjunction.counit_intertwines (P := P₀) (W) (h₀) (d) (e) LinearMap.id
    (D).incl (EnvelopingCoinduction.counit_intertwines (D) (W).action)
  change Representations.IntertwinesRestriction (D).incl (r) (S) (W) (e₂.comp e₁)
  constructor
  · intro X x
    change e₂ (e₁ ((S).action X.val x)) = (W).action X (e₂ (e₁ x))
    have h₁ : e₁ ((S).action X.val x) = (M).action X.val (e₁ x) := he₁.1 X.val x
    exact (congrArg e₂ h₁).trans (he₂.1 X (e₁ x))
  · apply LinearMap.ext
    intro x
    have h₁ : (M).coact (e₁ x) = TensorProduct.map e₁ (r) ((S).coact x) :=
      LinearMap.congr_fun he₁.2 x
    have h₂ : (W).coact (e₂ (e₁ x)) = TensorProduct.map e₂ LinearMap.id ((M).coact (e₁ x)) :=
      LinearMap.congr_fun he₂.2 (e₁ x)
    calc
      (W).coact (e₂ (e₁ x)) = TensorProduct.map e₂ LinearMap.id ((M).coact (e₁ x)) := h₂
      _ = TensorProduct.map e₂ LinearMap.id (TensorProduct.map e₁ (r) ((S).coact x)) :=
        congrArg (TensorProduct.map e₂ LinearMap.id) h₁
      _ = TensorProduct.map (e₂.comp e₁) (r) ((S).coact x) := by
        rw [TensorProduct.map_map, LinearMap.id_comp]

/-- Evaluation at the identity maps the compact multiplicity space into
the space of intertwiners to the normalized inducing coefficient for
the compact subgroup of the parabolic. -/
def parameterEvaluationCompactHom
    {V : Type u} [AddCommGroup V] [Module ℂ V] (dV : TauCeti.Comodule ℂ A V) :
    letI := dV
    letI := (S).coaction
    letI : TauCeti.Comodule ℂ B V := Corestrict N.parabolicData.compact.coordinate.toCoalgHom
    letI := (W).coaction
    Hom ℂ A V (S).V →ₗ[ℂ] Hom ℂ B V (W).V := by
  let _ := dV
  let _ := (S).coaction
  let r₀ := N.parabolicData.compact.coordinate.toCoalgHom
  let dV₀ : TauCeti.Comodule ℂ B V := Corestrict r₀
  let dS₀ : TauCeti.Comodule ℂ B (S).V := Corestrict r₀
  let _ := dV₀
  let _ := dS₀
  let _ := (W).coaction
  let ε := N.parameterEvaluation hP χ Z
  let E : Hom ℂ B (S).V (W).V := ⟨ε, by
    apply LinearMap.ext
    intro x
    change ε.rTensor B (TensorProduct.map LinearMap.id (r) ((S).coact x)) = (W).coact (ε x)
    rw [LinearMap.rTensor_map, LinearMap.comp_id]
    exact (LinearMap.congr_fun (N.parameterEvaluation_intertwinesRestriction hP χ Z).2 x).symm⟩
  exact
    { toFun := fun j ↦ E.comp (corestrictHom r₀ j)
      map_add' := fun _ _ ↦ Hom.ext fun _ ↦ map_add ε _ _
      map_smul' := fun _ _ ↦ Hom.ext fun _ ↦ map_smul ε _ _ }

/-- Evaluation at the identity is injective on each compact multiplicity
space of the normalized ordinary induction. -/
theorem parameterEvaluationCompactHom_injective
    (hspan : (D).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    {V : Type u} [AddCommGroup V] [Module ℂ V] (dV : TauCeti.Comodule ℂ A V) :
    Function.Injective (N.parameterEvaluationCompactHom hP χ Z dV) := by
  let _ := dV
  let _ := (S).coaction
  let _ : TauCeti.Comodule ℂ B V := Corestrict N.parabolicData.compact.coordinate.toCoalgHom
  let _ := (W).coaction
  let F := N.parameterEvaluationCompactHom hP χ Z dV
  change Function.Injective F
  intro j₁ j₂ hj
  let j₀ := j₁ + (-1 : ℂ) • j₂
  have hz : F j₀ = 0 := by
    change F (j₁ + (-1 : ℂ) • j₂) = 0
    rw [map_add, map_smul, hj]
    apply TauCeti.Comodule.Hom.ext
    intro v
    change (F j₂) v + (-1 : ℂ) • (F j₂) v = 0
    rw [neg_one_smul, add_neg_cancel]
  have he (v : V) : N.parameterEvaluation hP χ Z (j₀ v) = 0 :=
    DFunLike.congr_fun hz v
  have hzero := N.parameterEvaluation_compactMap_eq_zero hP χ Z hspan j₀ he
  apply TauCeti.Comodule.Hom.ext
  intro v
  have hv := LinearMap.congr_fun hzero v
  change j₁ v + (-1 : ℂ) • j₂ v = 0 at hv
  rw [neg_one_smul, ← sub_eq_add_neg] at hv
  exact sub_eq_zero.mp hv

end NormalizedData

end ClassicalFPP.OrdinaryInduction
