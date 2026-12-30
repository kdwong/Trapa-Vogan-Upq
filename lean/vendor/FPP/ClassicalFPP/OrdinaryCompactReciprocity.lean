import ClassicalFPP.CompactRestrictionColinearity
import ClassicalFPP.OrdinaryCompactEvaluation
import ClassicalFPP.OrdinaryRationalGenerators
import ClassicalFPP.RationalInductionLift
import ClassicalFPP.RationalFiniteDual

/-! Reciprocity for normalized ordinary induction and its compact multiplicity spaces. -/

noncomputable section

open CategoryTheory TauCeti.Comodule
open ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

open ClassicalFPP.SectionFour
universe u

variable {A B g l : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
    [LieRing l] [LieAlgebra ℂ l] {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : NormalizedData P L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{u} L)

local notation "Fibre" => pairCharacterTwist χ (N.inflationFunctor.obj Z)
local notation "D" => N.parabolicData.parabolic
local notation "P₀" => N.parabolicData.ambientPair
local notation "h₀" => N.parabolicData.ambient_bracket
local notation "r₀" => N.parabolicData.compact.coordinate.toCoalgHom
local notation "r" => (r₀).toLinearMap
local notation "M" => (RationalCoinduction.lieCoinductionFunctor (D) (P₀)
    N.parabolicData.parabolicPair (h₀) N.parabolicData.parabolic_adjoint
    N.parabolicData.parabolic_inclusion).obj (Fibre)
local notation "S" => (M).zuckermanModule (P := P) hP (r)
local notation "d" => EnvelopingCoinduction.action (D) (Fibre).action
local notation "envCounit" => EnvelopingCoinduction.counit (D) (Fibre).action

/-- The composite of the two coinduction counits lifts an intertwiner
from parabolic restriction to the normalized inducing coefficient uniquely. -/
theorem parameterEvaluation_existsUnique_lift (X : Representations.{u} P) (f : X.V →ₗ[ℂ] (Fibre).V)
    (hf : Representations.IntertwinesRestriction (D).incl (r) X (Fibre) f) :
    ∃! F : X.V →ₗ[ℂ] (S).V, X.Intertwines (S) F ∧
      (N.parameterEvaluation hP χ Z).comp F = f := by
  let X₀ := Representations.restrictCompact N.parabolicData.compact X
  have hf₀ : Representations.IntertwinesRestriction (D).incl LinearMap.id X₀ (Fibre) f := by
    exact ⟨hf.1,(Representations.restrictCompact_colinear_iff
      N.parabolicData.compact X (Fibre) f).mpr hf.2⟩
  obtain ⟨G, ⟨hG, hGe⟩, uniqueG⟩ :=
    RationalAdjunction.existsUnique_lift (P := P₀) (Fibre) (h₀) (d) (envCounit) LinearMap.id
      (D).incl X₀ f hf₀ (by
        refine ⟨EnvelopingCoinduction.lift (D) (Fibre).action X₀.action f hf₀.1, ⟨?_, ?_⟩, ?_⟩
        · exact EnvelopingCoinduction.lift_intertwines (D) (Fibre).action X₀.action f hf₀.1
        · exact LinearMap.ext (EnvelopingCoinduction.counit_lift (D) (Fibre).action X₀.action f hf₀.1)
        · intro G' hG'
          exact EnvelopingCoinduction.lift_unique (D) (Fibre).action X₀.action f hf₀.1 hG'.1
            (LinearMap.congr_fun hG'.2))
  have hG₀ : Representations.IntertwinesRestriction LieHom.id (r) X (M) G :=
    (Representations.restrictCompact_intertwines_iff N.parabolicData.compact X (M) G).mp hG
  obtain ⟨F, ⟨hF, hFe⟩, uniqueF⟩ := ((M).isZuckerman_zuckermanModule (P := P) hP (r)).2 X G hG₀
  let e₁ := (M).zuckermanCounit (P := P) hP (r)
  let e₂ := RationalAdjunction.counit (P := P₀) (Fibre) (h₀) (d) (envCounit) LinearMap.id
  refine ⟨F, ⟨hF, ?_⟩, ?_⟩
  · change (e₂.comp e₁).comp F = f
    rw [LinearMap.comp_assoc, show e₁.comp F = G from hFe, hGe]
  · intro F' hF'
    have he₁ := ((M).isZuckerman_zuckermanModule (P := P) hP (r)).1
    have hG' : Representations.IntertwinesRestriction LieHom.id (r) X (M) (e₁.comp F') := by
      refine ⟨fun x v ↦ (congrArg e₁ (hF'.1.1 x v)).trans (he₁.1 x (F' v)), ?_⟩
      rw [← LinearMap.comp_assoc, he₁.2, LinearMap.comp_assoc, hF'.1.2,
        ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.comp_id]
    have hG'' : X₀.Intertwines (M) (e₁.comp F') :=
      (Representations.restrictCompact_intertwines_iff N.parabolicData.compact X (M) _).mpr hG'
    apply uniqueF F'
    refine ⟨hF'.1, uniqueG _ ⟨hG'', ?_⟩⟩
    have hε := hF'.2
    change (e₂.comp e₁).comp F' = f at hε
    change e₂.comp (e₁.comp F') = f
    rwa [LinearMap.comp_assoc] at hε

/-- A parabolic intertwiner lifts to the normalized induced module with its
prescribed evaluation at the identity. -/
theorem parameterEvaluation_exists_lift (X : Representations.{u} P) (f : X.V →ₗ[ℂ] (Fibre).V)
    (hf : Representations.IntertwinesRestriction (D).incl (r) X (Fibre) f) :
    ∃ F : X.V →ₗ[ℂ] (S).V, X.Intertwines (S) F ∧
      (N.parameterEvaluation hP χ Z).comp F = f :=
  (N.parameterEvaluation_existsUnique_lift hP χ Z X f hf).exists

/-- Two presentations of the same normalized algebraic inducing datum
give isomorphic induced modules. The two evaluations are identified by
the identity of the common inducing coefficient. -/
theorem parameterIso_of_equal_inducing_differential (N' : NormalizedData P L)
    (χ' : PairCharacter N'.parabolicData.parabolicPair)
    (p : N'.parabolicData.parabolic ≃ₗ⁅ℂ⁆ (D)) (hp : ∀ x, (p x).val = x.val)
    (hr : (r) = N'.parabolicData.compact.coordinate.toCoalgHom.toLinearMap)
    (hproj : ∀ x, N.parabolicData.projection (p x) = N'.parabolicData.projection x)
    (hd : ∀ x, N.halfDensity.differential (p x) + χ.differential (p x) =
      N'.halfDensity.differential x + χ'.differential x)
    (hχ : (χ.value : B) = 1) (hχ' : (χ'.value : B) = 1) :
    ∃ E : ((N.parameterFunctor χ hP).obj Z) ≅ ((N'.parameterFunctor χ' hP).obj Z),
      (N'.parameterEvaluation hP χ' Z).comp (Representations.linearMap E.hom) =
        N.parameterEvaluation hP χ Z := by
  let X := (N.parameterFunctor χ hP).obj Z
  let Y := (N'.parameterFunctor χ' hP).obj Z
  let U := pairCharacterTwist χ (N.inflationFunctor.obj Z)
  let V := pairCharacterTwist χ' (N'.inflationFunctor.obj Z)
  let e := N.parameterEvaluation hP χ Z
  let f := N'.parameterEvaluation hP χ' Z
  have he := N.parameterEvaluation_intertwinesRestriction hP χ Z
  have hf := N'.parameterEvaluation_intertwinesRestriction hP χ' Z
  have hW : U.coaction = V.coaction :=
    (N.parameterFibre_coaction_eq χ Z hχ).trans (N'.parameterFibre_coaction_eq χ' Z hχ').symm
  have hco : U.coact = V.coact :=
    congrArg (fun c : TauCeti.Comodule ℂ B Z.V ↦ c.coact) hW
  have he' : Representations.IntertwinesRestriction N'.parabolicData.parabolic.incl
      N'.parabolicData.compact.coordinate.toCoalgHom.toLinearMap X V e := by
    refine ⟨fun x v ↦ ?_, ?_⟩
    · change e (X.action x.val v) = V.action x (e v)
      rw [← hp x, N.parameterEvaluation_action, N'.parameterFibre_action, hproj, hd]
    · change V.coact.comp e = (TensorProduct.map e N'.parabolicData.compact.coordinate.toLinearMap).comp X.coact
      rw [← hco, ← hr]
      exact he.2
  have hback : Representations.IntertwinesRestriction (D).incl r Y U f := by
    refine ⟨fun x v ↦ ?_, ?_⟩
    · obtain ⟨y, rfl⟩ := p.surjective x
      change f (Y.action (p y).val v) = U.action (p y) (f v)
      rw [hp y, N'.parameterEvaluation_action, N.parameterFibre_action, hproj, hd]
    · change U.coact.comp f = (TensorProduct.map f (r)).comp Y.coact
      rw [hco, hr]
      exact hf.2
  obtain ⟨j, ⟨hj, hje⟩, _⟩ := N'.parameterEvaluation_existsUnique_lift hP χ' Z X e he'
  obtain ⟨k, ⟨hk, hke⟩, _⟩ := N.parameterEvaluation_existsUnique_lift hP χ Z Y f hback
  obtain ⟨_, _, hX⟩ := N.parameterEvaluation_existsUnique_lift hP χ Z X e he
  obtain ⟨_, _, hY⟩ := N'.parameterEvaluation_existsUnique_lift hP χ' Z Y f hf
  have hkj : k.comp j = LinearMap.id :=
    (hX _ ⟨Representations.intertwines_comp hk hj, by rw [← LinearMap.comp_assoc, hke, hje]⟩).trans
      (hX _ ⟨Representations.intertwines_id X, LinearMap.comp_id _⟩).symm
  have hjk : j.comp k = LinearMap.id :=
    (hY _ ⟨Representations.intertwines_comp hj hk, by rw [← LinearMap.comp_assoc, hje, hke]⟩).trans
      (hY _ ⟨Representations.intertwines_id Y, LinearMap.comp_id _⟩).symm
  exact ⟨Representations.isoOfLinearEquiv (LinearEquiv.ofLinearMap j k hjk hkj) hj, hje⟩

/-- An intertwiner on the intermediate Levi induces a unique map with
the prescribed action on ordinary parabolic evaluation. Both maps are
morphisms of algebraic pairs. -/
theorem parameterEvaluation_induce_intertwiner {Z' : Representations.{u} L} (T : Z ⟶ Z') :
    ∃! F : ((N.parameterFunctor χ hP).obj Z).V →ₗ[ℂ]
        ((N.parameterFunctor χ hP).obj Z').V,
      ((N.parameterFunctor χ hP).obj Z).Intertwines ((N.parameterFunctor χ hP).obj Z') F ∧
      (N.parameterEvaluation hP χ Z').comp F =
        (Representations.linearMap T).comp (N.parameterEvaluation hP χ Z) := by
  let T₀ := (characterTwistFunctor χ).map (N.inflationFunctor.map T)
  have hT := Representations.morphism_intertwines T₀
  have he := N.parameterEvaluation_intertwinesRestriction hP χ Z
  let e := N.parameterEvaluation hP χ Z
  let f := Representations.linearMap T
  apply N.parameterEvaluation_existsUnique_lift hP χ Z' _ (f.comp e)
  refine ⟨fun x v ↦ (congrArg f (he.1 x v)).trans (hT.1 x (e v)), ?_⟩
  change (pairCharacterTwist χ (N.inflationFunctor.obj Z')).coact.comp (f.comp e) =
    (TensorProduct.map (f.comp e) (r)).comp (S).coact
  have hTcompact : (pairCharacterTwist χ (N.inflationFunctor.obj Z')).coact.comp f =
      (TensorProduct.map f (LinearMap.id : B →ₗ[ℂ] B)).comp (Fibre).coact := hT.2
  rw [← LinearMap.comp_assoc, hTcompact, LinearMap.comp_assoc, he.2,
    ← LinearMap.comp_assoc, ← TensorProduct.map_comp, LinearMap.id_comp]

/-- After ordinary induction in stages, a proposed ambient factor is the
induced rank-one morphism if it has the same action on the specified
parabolic evaluation. -/
theorem parameterEvaluation_intertwiner_eq_of_rankOne
    {Z' : Representations.{u} L} (T : Z ⟶ Z')
    (A F : ((N.parameterFunctor χ hP).obj Z) ⟶ ((N.parameterFunctor χ hP).obj Z'))
    (hA : (N.parameterEvaluation hP χ Z').comp (Representations.linearMap A) =
      (Representations.linearMap T).comp (N.parameterEvaluation hP χ Z))
    (hF : (N.parameterEvaluation hP χ Z').comp (Representations.linearMap F) =
      (Representations.linearMap T).comp (N.parameterEvaluation hP χ Z)) : A = F := by
  obtain ⟨_, _, huniq⟩ := N.parameterEvaluation_induce_intertwiner hP χ Z T
  apply Representations.hom_ext
  exact (huniq _ ⟨Representations.morphism_intertwines A, hA⟩).trans
    (huniq _ ⟨Representations.morphism_intertwines F, hF⟩).symm

/-- A factor with the prescribed rank-one evaluation is the image of
the local operator under the actual normalized ordinary functor. -/
theorem parameterEvaluation_intertwiner_eq_map
    {Z' : Representations.{u} L} (T : Z ⟶ Z')
    (A : ((N.parameterFunctor χ hP).obj Z) ⟶ ((N.parameterFunctor χ hP).obj Z'))
    (hA : (N.parameterEvaluation hP χ Z').comp (Representations.linearMap A) =
      (Representations.linearMap T).comp (N.parameterEvaluation hP χ Z)) :
    A = (N.parameterFunctor χ hP).map T :=
  N.parameterEvaluation_intertwiner_eq_of_rankOne hP χ Z T A _ hA
    (N.parameterEvaluation_map hP χ Z T)

/-- For two stages identifications, the evaluation formula on the
intermediate coefficient determines the actual ambient factor. -/
theorem parameterEvaluation_staged_factor
    {X Y : Representations.{u} P} {Z' : Representations.{u} L}
    (e : X ≅ (N.parameterFunctor χ hP).obj Z)
    (e' : Y ≅ (N.parameterFunctor χ hP).obj Z') (T : Z ⟶ Z') (F : X ⟶ Y)
    (hF : (N.parameterEvaluation hP χ Z').comp (Representations.linearMap (F ≫ e'.hom)) =
      (Representations.linearMap T).comp ((N.parameterEvaluation hP χ Z).comp (Representations.linearMap e.hom))) :
    F = e.hom ≫ (N.parameterFunctor χ hP).map T ≫ e'.inv := by
  have hStage : e.inv ≫ F ≫ e'.hom = (N.parameterFunctor χ hP).map T := by
    apply N.parameterEvaluation_intertwiner_eq_map hP χ Z T
    rw [Representations.linearMap_comp, ← LinearMap.comp_assoc, hF]
    apply LinearMap.ext
    intro x
    have hx := LinearMap.congr_fun (congrArg Representations.linearMap e.inv_hom_id) x
    change Representations.linearMap e.hom (Representations.linearMap e.inv x) = x at hx
    exact congrArg (fun u ↦ Representations.linearMap T (N.parameterEvaluation hP χ Z u)) hx
  calc
    F = e.hom ≫ (e.inv ≫ F ≫ e'.hom) ≫ e'.inv := by simp
    _ = _ := by rw [hStage]

/-- Under the compact identifications preserving the two evaluations,
varying the outer split character leaves the compact map induced by a
fixed morphism of the intermediate coefficients unchanged. -/
theorem parameterEvaluation_inducedMap_compact_naturality
    (χ₀ : PairCharacter N.parabolicData.parabolicPair) {Z' : Representations.{u} L}
    (T : Z ⟶ Z') (hspan : (D).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤) :
    let X₀ := (N.parameterFunctor χ₀ hP).obj Z
    let X := (N.parameterFunctor χ hP).obj Z
    let Y₀ := (N.parameterFunctor χ₀ hP).obj Z'
    let Y := (N.parameterFunctor χ hP).obj Z'
    letI := X₀.coaction
    letI := X.coaction
    letI := Y₀.coaction
    letI := Y.coaction
    ∀ (i : Hom ℂ A X₀.V X.V) (j : Hom ℂ A Y₀.V Y.V),
      (∀ x, N.parameterEvaluation hP χ Z (i x) = N.parameterEvaluation hP χ₀ Z x) →
      (∀ y, N.parameterEvaluation hP χ Z' (j y) = N.parameterEvaluation hP χ₀ Z' y) →
      ∀ x, Representations.linearMap ((N.parameterFunctor χ hP).map T) (i x) =
        j (Representations.linearMap ((N.parameterFunctor χ₀ hP).map T) x) := by
  intro X₀ X Y₀ Y i j hi hj
  letI := X₀.coaction
  letI := X.coaction
  letI := Y₀.coaction
  letI := Y.coaction
  let F := (N.parameterFunctor χ hP).map T
  let F₀ := (N.parameterFunctor χ₀ hP).map T
  let f : Hom ℂ A X.V Y.V := ⟨Representations.linearMap F, (Representations.morphism_intertwines F).2.symm⟩
  let f₀ : Hom ℂ A X₀.V Y₀.V := ⟨Representations.linearMap F₀, (Representations.morphism_intertwines F₀).2.symm⟩
  have he : f.comp i = j.comp f₀ := by
    letI : TauCeti.Comodule ℂ B X₀.V := Corestrict (r₀)
    letI := (pairCharacterTwist χ (N.inflationFunctor.obj Z')).coaction
    apply N.parameterEvaluationCompactHom_injective hP χ Z' hspan X₀.coaction
    apply Hom.ext
    intro x
    change N.parameterEvaluation hP χ Z' (Representations.linearMap F (i x)) =
      N.parameterEvaluation hP χ Z' (j (Representations.linearMap F₀ x))
    rw [hj]
    calc
      _ = Representations.linearMap T (N.parameterEvaluation hP χ Z (i x)) :=
        LinearMap.congr_fun (N.parameterEvaluation_map hP χ Z T) (i x)
      _ = Representations.linearMap T (N.parameterEvaluation hP χ₀ Z x) := congrArg _ (hi x)
      _ = _ := (LinearMap.congr_fun (N.parameterEvaluation_map hP χ₀ Z T) x).symm
  intro x
  exact DFunLike.congr_fun he x

/-- An evaluation-preserving compact isomorphism for a fixed inducing
coefficient restricts to a compact isomorphism for every split summand
of that coefficient. -/
theorem parameterEvaluation_retract_compactEquiv
    (χ₀ : PairCharacter N.parabolicData.parabolicPair) {W : Representations.{u} L}
    (i : W ⟶ Z) (p : Z ⟶ W) (hip : i ≫ p = 𝟙 W)
    (hspan : (D).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤) :
    let F₀ := N.parameterFunctor χ₀ hP
    let F := N.parameterFunctor χ hP
    let X₀ := F₀.obj Z
    let X := F.obj Z
    let W₀ := F₀.obj W
    let W' := F.obj W
    letI := X₀.coaction
    letI := X.coaction
    letI := W₀.coaction
    letI := W'.coaction
    ∀ (j : Hom ℂ A X₀.V X.V) (k : Hom ℂ A X.V X₀.V),
      Function.LeftInverse k j → Function.RightInverse k j →
      (∀ x, N.parameterEvaluation hP χ Z (j x) = N.parameterEvaluation hP χ₀ Z x) →
      ∃ e : Hom ℂ A W₀.V W'.V, Function.Bijective e ∧
        ∀ x, N.parameterEvaluation hP χ W (e x) = N.parameterEvaluation hP χ₀ W x := by
  intro F₀ F X₀ X W₀ W' j k hkj hjk he
  letI := X₀.coaction
  letI := X.coaction
  letI := W₀.coaction
  letI := W'.coaction
  let i₀ := Representations.toComoduleHom (Representations.morphism_intertwines (F₀.map i))
  let i₁ := Representations.toComoduleHom (Representations.morphism_intertwines (F.map i))
  let p₀ := Representations.toComoduleHom (Representations.morphism_intertwines (F₀.map p))
  let p₁ := Representations.toComoduleHom (Representations.morphism_intertwines (F.map p))
  have hret₀ (x : W₀.V) : p₀ (i₀ x) = x := by
    have h : F₀.map i ≫ F₀.map p = 𝟙 W₀ := by rw [← F₀.map_comp, hip, F₀.map_id]
    exact LinearMap.congr_fun (congrArg Representations.linearMap h) x
  have hret₁ (x : W'.V) : p₁ (i₁ x) = x := by
    have h : F.map i ≫ F.map p = 𝟙 W' := by rw [← F.map_comp, hip, F.map_id]
    exact LinearMap.congr_fun (congrArg Representations.linearMap h) x
  have hJ (x : X₀.V) : i₁ (p₁ (j x)) = j (i₀ (p₀ x)) := by
    have h := N.parameterEvaluation_inducedMap_compact_naturality hP χ Z χ₀ (p ≫ i)
      hspan j j he he x
    change Representations.linearMap (F.map (p ≫ i)) (j x) =
      j (Representations.linearMap (F₀.map (p ≫ i)) x) at h
    rw [F.map_comp, F₀.map_comp, Representations.linearMap_comp, Representations.linearMap_comp] at h
    exact h
  let a := p₁.comp (j.comp i₀)
  let b := p₀.comp (k.comp i₁)
  have hba : Function.LeftInverse b a := by
    intro x
    change p₀ (k (i₁ (p₁ (j (i₀ x))))) = x
    rw [hJ, hkj, hret₀, hret₀]
  have hab : Function.RightInverse b a := by
    intro x
    change p₁ (j (i₀ (p₀ (k (i₁ x))))) = x
    rw [← hJ, hjk, hret₁, hret₁]
  refine ⟨a, ⟨hba.injective, hab.surjective⟩, fun x ↦ ?_⟩
  change N.parameterEvaluation hP χ W (Representations.linearMap (F.map p) (j (i₀ x))) = _
  calc
    _ = Representations.linearMap p (N.parameterEvaluation hP χ Z (j (i₀ x))) :=
      LinearMap.congr_fun (N.parameterEvaluation_map hP χ Z p) _
    _ = Representations.linearMap p (N.parameterEvaluation hP χ₀ Z (i₀ x)) :=
      congrArg (Representations.linearMap p) (he (i₀ x))
    _ = Representations.linearMap p (Representations.linearMap i (N.parameterEvaluation hP χ₀ W x)) :=
      congrArg (Representations.linearMap p) (LinearMap.congr_fun (N.parameterEvaluation_map hP χ₀ W i) x)
    _ = N.parameterEvaluation hP χ₀ W x := by
      rw [← LinearMap.comp_apply, ← Representations.linearMap_comp, hip, Representations.linearMap_id]
      rfl

/-- Injectivity of an intermediate intertwiner on the restricted compact
multiplicity implies injectivity of its induced map on the ambient
multiplicity. The maps use the algebraic ordinary modules and their
specified evaluations. -/
theorem parameterEvaluation_induced_multiplicity_injective
    (hspan : (D).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    {Z' : Representations.{u} L} (T : Z ⟶ Z')
    (F : ((N.parameterFunctor χ hP).obj Z) ⟶ ((N.parameterFunctor χ hP).obj Z'))
    (hF : (N.parameterEvaluation hP χ Z').comp (Representations.linearMap F) =
      (Representations.linearMap T).comp (N.parameterEvaluation hP χ Z))
    {V : Type u} [AddCommGroup V] [Module ℂ V] (dV : TauCeti.Comodule ℂ A V) :
    letI := dV
    letI := (S).coaction
    letI : TauCeti.Comodule ℂ B V := Corestrict (r₀)
    letI := (Fibre).coaction
    (∀ f g : Hom ℂ B V (Fibre).V,
      (∀ v, Representations.linearMap T (f v) = Representations.linearMap T (g v)) → f = g) →
    ∀ f g : Hom ℂ A V (S).V,
      (∀ v, Representations.linearMap F (f v) = Representations.linearMap F (g v)) → f = g := by
  letI := dV
  letI := (S).coaction
  letI : TauCeti.Comodule ℂ B V := Corestrict (r₀)
  letI := (Fibre).coaction
  intro hT f g hfg
  apply N.parameterEvaluationCompactHom_injective hP χ Z hspan dV
  apply hT
  intro v
  change Representations.linearMap T (N.parameterEvaluation hP χ Z (f v)) =
    Representations.linearMap T (N.parameterEvaluation hP χ Z (g v))
  have he (x : (S).V) := LinearMap.congr_fun hF x
  exact (he (f v)).symm.trans ((congrArg (N.parameterEvaluation hP χ Z') (hfg v)).trans (he (g v)))

/-- Injectivity on the restricted compact multiplicity passes to an
actual Knapp–Stein factor expressed by two inducing evaluations. -/
theorem parameterEvaluation_staged_multiplicity_injective
    (hspan : (D).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (hχ : (χ.value : B) = 1)
    {X Y : Representations.{u} P} {Z' : Representations.{u} L}
    (e : X ≅ (N.parameterFunctor χ hP).obj Z)
    (e' : Y ≅ (N.parameterFunctor χ hP).obj Z') (T : Z ⟶ Z') (F : X ⟶ Y)
    (hF : (N.parameterEvaluation hP χ Z').comp (Representations.linearMap (F ≫ e'.hom)) =
      (Representations.linearMap T).comp ((N.parameterEvaluation hP χ Z).comp (Representations.linearMap e.hom)))
    {V : Type u} [AddCommGroup V] [Module ℂ V] (dV : TauCeti.Comodule ℂ A V) :
    letI := dV
    letI : TauCeti.Comodule ℂ B V := Corestrict (r₀)
    letI := Z.coaction
    letI := X.coaction
    (∀ f g : Hom ℂ B V Z.V,
      (∀ v, Representations.linearMap T (f v) = Representations.linearMap T (g v)) → f = g) →
    ∀ f g : Hom ℂ A V X.V,
      (∀ v, Representations.linearMap F (f v) = Representations.linearMap F (g v)) → f = g := by
  letI := dV
  letI : TauCeti.Comodule ℂ B V := Corestrict (r₀)
  letI := Z.coaction
  letI := X.coaction
  intro hT f g hfg
  let C := (N.parameterFunctor χ hP).obj Z
  letI := C.coaction
  let E := Representations.toComoduleHom (Representations.morphism_intertwines e.hom)
  let E' := Representations.toComoduleHom (Representations.morphism_intertwines e.inv)
  have hA := N.parameterEvaluation_staged_factor hP χ Z e e' T F hF
  let induced := (N.parameterFunctor χ hP).map T
  have hEq : E.comp f = E.comp g := by
    let Inj (c : TauCeti.Comodule ℂ B Z.V) : Prop :=
      letI := c
      ∀ f g : Hom ℂ B V Z.V,
        (∀ v, Representations.linearMap T (f v) = Representations.linearMap T (g v)) → f = g
    have hFibre : Inj (Fibre).coaction :=
      (N.parameterFibre_coaction_eq χ Z hχ).symm ▸ (show Inj Z.coaction from hT)
    apply N.parameterEvaluation_induced_multiplicity_injective hP χ Z hspan T induced
      (N.parameterEvaluation_map hP χ Z T) dV hFibre
    intro v
    have hv := congrArg (Representations.linearMap e'.hom) (hfg v)
    have hComp : F ≫ e'.hom = e.hom ≫ induced := by rw [hA]; simp [induced]
    change Representations.linearMap (F ≫ e'.hom) (f v) =
      Representations.linearMap (F ≫ e'.hom) (g v) at hv
    rw [hComp] at hv
    exact hv
  have hInv (x : X.V) : E' (E x) = x :=
    LinearMap.congr_fun (congrArg Representations.linearMap e.hom_inv_id) x
  ext v
  exact (hInv (f v)).symm.trans ((congrArg E' (DFunLike.congr_fun hEq v)).trans (hInv (g v)))

open TauCeti.UniversalEnvelopingAlgebra

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ

/-- If the compact and parabolic Lie algebras span the ambient algebra
and the compact inducing group has tangent algebra their intersection,
each compact inducing-coefficient map lifts to normalized ordinary induction. -/
theorem parameterEvaluationCompactHom_surjective_of_tangent_intersection
    (k : LieSubalgebra ℂ g) (Q : GKCoordinates A k) [Q.Presentation] (V : Representations.{u} Q)
    (hinc : k.incl.comp Q.inclusion = P.inclusion)
    (hA : (k.incl.toLinearMap.rTensor A).comp Q.adjoint.coact = P.adjoint.coact.comp k.incl.toLinearMap)
    (hder : letI := P.adjoint; ∀ (t : AlgebraicGroupLieAlgebra ℂ A) (x : g),
      coactComponent (tangentFunctional A t) x = ⁅P.inclusion t, x⁆)
    (hspan : (D).toSubmodule ⊔ k.toSubmodule = ⊤)
    (hinter : ∀ x : (D), (x : g) ∈ k → x ∈ N.parabolicData.parabolicPair.inclusion.range) :
    Function.Surjective (N.parameterEvaluationCompactHom hP χ Z V.coaction) := by
  let _ := V.coaction
  let _ := (S).coaction
  let _ : TauCeti.Comodule ℂ B V.V := Corestrict (r₀)
  let _ := (Fibre).coaction
  intro φ
  let X := RationalInduction.pairModule k P Q V hP hA hinc hder
  let X₀ := Representations.restrictCompact N.parabolicData.compact X
  let _ := X.coaction
  let _ : TauCeti.Comodule ℂ A X₀.V := X.coaction
  let _ : TauCeti.Comodule ℂ B X₀.V := X₀.coaction
  let j := compactLieInducedGenerator k V.action
  let J : Hom ℂ A V.V X.V := ⟨j, by
    change j.rTensor A ∘ₗ V.coact = X.coact.comp j
    dsimp only [X]
    unfold Representations.coact
    rw [RationalInduction.pairModule_coaction]
    exact RationalInduction.generator_rational k V.action P.adjoint hP
      Q.adjoint V.coaction hA (RationalInduction.inducing_covariance k Q V)⟩
  have hJ₀ := Representations.restricted_generator N.parabolicData.compact X V.coaction j J.map_coact
  have hφ (x : k.comap (D).incl) (v : V.V) :
      φ (V.action (parabolicCompactIntersectionInclusion (D) k x) v) =
        (Fibre).action x.val (φ v) := by
    obtain ⟨t, ht⟩ := hinter x.val x.property
    let a := N.parabolicData.compact.tangent t
    have hi : Q.inclusion a = parabolicCompactIntersectionInclusion (D) k x := by
      apply Subtype.ext
      calc
        ((Q.inclusion a : k) : g) = P.inclusion a := DFunLike.congr_fun hinc a
        _ = (P₀).inclusion t := (DFunLike.congr_fun N.parabolicData.compact.inclusion_eq t).symm
        _ = (x.val : g) := (DFunLike.congr_fun N.parabolicData.parabolic_inclusion t).symm.trans
          (congrArg Subtype.val ht)
    rw [← hi]
    change φ (V.action (Q.inclusion a) v) = (Fibre).action x.val (φ v)
    rw [← ht]
    have hv := LinearMap.congr_fun (V.differential a) v
    have hw := LinearMap.congr_fun ((Fibre).differential t) (φ v)
    have htan : LinearMap.tensorComponent (tangentFunctional B t)
        (TensorProduct.map LinearMap.id (r) (V.coact v)) =
          LinearMap.tensorComponent (tangentFunctional A a) (V.coact v) := by
      rw [LinearMap.tensorComponent_map, LinearMap.id_apply, N.parabolicData.compact.tangent_eq]
    exact (congrArg φ (hv.trans htan.symm)).trans
      ((RationalComodule.differential_natural t φ v).symm.trans hw.symm)
  obtain ⟨F, ⟨hgen, hF⟩, _⟩ := existsUnique_parabolicLift_of_sup_eq_top
    (D) k hspan V.action (Fibre).action φ.toLinearMap hφ
  have hLie (x : (D)) (w : X.V) : F (X.action x.val w) = (Fibre).action x (F w) := by
    have hh := hF (UniversalEnvelopingAlgebra.ι ℂ x) w
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, UniversalEnvelopingAlgebra.lift_ι_apply] at hh
    exact hh
  let Xp := Representations.inflate (D).incl N.parabolicData.parabolic_inclusion
    N.parabolicData.parabolic_adjoint X₀
  have hcol : F.rTensor B ∘ₗ Xp.coact = (Fibre).coact ∘ₗ F := by
    refine colinear_of_lie_generators Xp (Fibre) (Corestrict (r₀)) j φ.toLinearMap
      ?_ φ.map_coact F hLie hgen
      (fun E hjE hstable ↦ compactLieInduced_parabolic_generates (D) k hspan V.action E hjE hstable)
    dsimp only [Xp]
    rw [Representations.inflate_coact]
    exact hJ₀
  dsimp only [Xp] at hcol
  rw [Representations.inflate_coact] at hcol
  have hres : Representations.IntertwinesRestriction (D).incl (r) X (Fibre) F := by
    exact ⟨hLie,(Representations.restrictCompact_colinear_iff
      N.parabolicData.compact X (Fibre) F).mp hcol.symm⟩
  obtain ⟨T, hT, hTe⟩ := N.parameterEvaluation_exists_lift hP χ Z X F hres
  let t : Hom ℂ A X.V (S).V := Representations.toComoduleHom hT
  refine ⟨t.comp J, TauCeti.Comodule.Hom.ext fun v ↦ ?_⟩
  change N.parameterEvaluation hP χ Z (T (j v)) = φ v
  exact (LinearMap.congr_fun hTe (j v)).trans (hgen v)

/-- Frobenius reciprocity on the locus where complex algebraic points
separate the compact inducing coordinate algebra. -/
theorem parameterEvaluationCompactHom_surjective
    (k : LieSubalgebra ℂ g) (Q : GKCoordinates A k) [Q.Presentation] (V : Representations.{u} Q)
    (hinc : k.incl.comp Q.inclusion = P.inclusion)
    (hA : (k.incl.toLinearMap.rTensor A).comp Q.adjoint.coact = P.adjoint.coact.comp k.incl.toLinearMap)
    (hder : letI := P.adjoint; ∀ (t : AlgebraicGroupLieAlgebra ℂ A) (x : g),
      coactComponent (tangentFunctional A t) x = ⁅P.inclusion t, x⁆)
    (_hB : AlgebraicPointsSeparate B)
    (hspan : (D).toSubmodule ⊔ k.toSubmodule = ⊤)
    (hinter : ∀ x : (D), (x : g) ∈ k → x ∈ N.parabolicData.parabolicPair.inclusion.range) :
    Function.Surjective (N.parameterEvaluationCompactHom hP χ Z V.coaction) :=
  N.parameterEvaluationCompactHom_surjective_of_tangent_intersection hP χ Z
    k Q V hinc hA hder hspan hinter

end ClassicalFPP.OrdinaryInduction.NormalizedData
