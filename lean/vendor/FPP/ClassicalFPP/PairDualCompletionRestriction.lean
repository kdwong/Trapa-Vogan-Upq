import ClassicalFPP.PairDualHeckeCompletion
import ClassicalFPP.PairHeckeDualTranspose
import ClassicalFPP.PairRestrictedDualRestriction
import ClassicalFPP.PairRestrictionAction

noncomputable section

open CategoryTheory WithConv ClassicalFPP.RationalComodule ClassicalFPP.CompactHecke
open scoped TensorProduct RingTheory.LinearMap

namespace ClassicalFPP.PairHecke

universe u

variable {C B ι κ g : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] {Q : GKCoordinates B g} [Q.Presentation] (r : GKCoordinates.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (X : Representations.{u} P) (hC : AlgebraicPointsSeparate C) (hB : AlgebraicPointsSeparate B)

local notation "H" => algebra D hD hDfin P hP
local notation "B⋆" => WithConv (B →ₗ[ℂ] ℂ)
local notation "H₀" => algebra S hS hSfin Q hQ
local notation "R" => (CompactHecke.algebra D : Type _)
local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)
local notation "i" => compactInclusion D hD hDfin P hP
local notation "e" => CompactHecke.localUnit D hD
local notation "V₀" => Representations.restrictCompact r X
local notation "W" => Representations.restrictedDualModule X hC hP
local notation "W₀" => Representations.restrictCompact r W
local notation "T" => Representations.restrictedDualModule V₀ hB hQ
local notation "inj" => Representations.linearMap (Representations.restrictCompactDual r X hC hB hP hQ)
local notation "ev" => restrictedDualEvaluation X.coaction hC
local notation "ev₀" => restrictedDualEvaluation (Representations.coaction V₀) hB
local notation "a" => action D hD hDfin hP W
local notation "a₀" => action S hS hSfin hQ
local notation "E" => pairDualHeckeCompletionEquiv D hD hDfin hP X hC
local notation "act" => restrictionRightLinear D hD hDfin S hS hSfin r hP hQ

private theorem restrictedDual_action_eval (b : H₀) (A : Module.End ℂ (V₀).V)
    (hA : ∀ (y : (T).V) (v : (V₀).V), ev₀ (a₀ T b y) v = ev₀ y (A v))
    (y : (W).V) (v : X.V) :
    ev (a₀ W₀ b y) v = ev y (A v) := by
  have hi := (action_intertwines_iff S hS hSfin hQ inj).2
    (Representations.morphism_intertwines (Representations.restrictCompactDual r X hC hB hP hQ)) b y
  have hev := Representations.restrictCompactDual_evaluation r X hC hB hP hQ
  exact (hev (a₀ W₀ b y) v).symm.trans
    ((congrArg (fun t : (T).V ↦ ev₀ t v) hi).trans ((hA (inj y) v).trans (hev y (A v))))

set_option maxHeartbeats 600000 in
/-- Under regular-module completion of the larger rational dual, the right restriction
multipliers act on full functionals by transposition of the corresponding smaller operators. -/
theorem dualCompletion_rightMultiplier (b : H₀) (A : Module.End ℂ (V₀).V)
    (hA : ∀ (y : (T).V) (v : (V₀).V), ev₀ (a₀ T b y) v = ev₀ y (A v))
    (φ : Module.Dual ℂ X.V) (k : H) :
    (E (φ.comp A)).val k = (E φ).val (act b k) := by
  let L := NonUnitalAlgHom.lmul ℂ H
  let F := E φ
  let F' := BalancedTensor.homAction act L a
    (fun k l y ↦ Eq.symm (restrictionRightLinear_left D hD hDfin S hS hSfin r hP hQ l k y))
    (restrictionRightLinear_mul D hD hDfin S hS hSfin r hP hQ) b F
  suffices hh : E (φ.comp A) = F' by exact congrArg (fun G ↦ G.val k) hh
  let er := regularCompactRestrictionEquiv D hD hDfin hP W
  refine er.injective (Subtype.ext (LinearMap.ext fun f ↦ ?_))
  have hleft := regularCompactRestrictionEquiv_apply D hD hDfin hP W (E (φ.comp A)) f
  have hright := regularCompactRestrictionEquiv_apply D hD hDfin hP W F' f
  refine hleft.trans (Eq.trans ?_ hright.symm)
  refine restrictedDualEvaluation_injective X.coaction hC (LinearMap.ext fun v ↦ ?_)
  let J : Module.End ℂ X.V :=
    (LinearMap.tensorComponent (convolutionAntipode (f : C⋆)).ofConv).comp X.coact
  let w := A (J v)
  let x := act b (i f)
  let hex := compactInclusion_rightUnit D hD hDfin hP x
  let hcut := inverseCut_eventually_id D hD X.coaction w
  let l := hex.choose ∪ hcut.choose
  have hx : x * i (e l) = x := hex.choose_spec l Finset.subset_union_left
  have hw : inverseCut D hD X.coaction l w = w := hcut.choose_spec l Finset.subset_union_right
  have hF : F.val x = a x (F.val (i (e l))) :=
    (congrArg F.val hx).symm.trans (F.property x (i (e l)))
  have hact := restrictionRightLinear_acts D hD hDfin S hS hSfin r hP hQ W b (i f) (F.val (i (e l)))
  change ev ((E (φ.comp A)).val (i f)) v = ev (F.val x) v
  calc
    _ = φ w := LinearMap.congr_fun (pairDualHeckeCompletionEquiv_evaluation D hD hDfin hP X hC (φ.comp A) f) v
    _ = ev (F.val (i (e l))) w := by
      symm
      rw [show ev (F.val (i (e l))) w =
        φ (inverseCut D hD X.coaction l w) from LinearMap.congr_fun
          (pairDualHeckeCompletionEquiv_evaluation D hD hDfin hP X hC φ (e l)) w, hw]
    _ = ev (a₀ W₀ b (F.val (i (e l)))) (J v) :=
      (restrictedDual_action_eval S hS hSfin r hP hQ X hC hB b A hA
        (F.val (i (e l))) (J v)).symm
    _ = ev (a (i f) (a₀ W₀ b (F.val (i (e l))))) v := by
      let y := a₀ W₀ b (F.val (i (e l)))
      have he : a (i f) y = LinearMap.tensorComponent (f : C⋆).ofConv ((W).coact y) :=
        pairAction_compact_apply D hD hDfin hP W f y
      unfold Representations.coact at he
      rw [Representations.restrictedDualModule_coaction hC hP X] at he
      have hdual := LinearMap.congr_fun
        (restrictedDual_fullDualAction X.coaction hC (f : C⋆) y) v
      exact hdual.symm.trans (congrArg (fun z : (W).V ↦ ev z v) he.symm)
    _ = ev (F.val x) v := congrArg (fun y : (W).V ↦ ev y v) (hact.symm.trans hF.symm)


local notation "L" => NonUnitalAlgHom.lmul ℂ H
local notation "hact" => BalancedTensor.homAction act L a
  (fun k l y ↦ Eq.symm (restrictionRightLinear_left D hD hDfin S hS hSfin r hP hQ l k y))
  (restrictionRightLinear_mul D hD hDfin S hS hSfin r hP hQ)
local notation "e₀" => fun t ↦ compactInclusion S hS hSfin Q hQ (CompactHecke.localUnit S hS t)
local notation "Local" => BalancedTensor.localVectors hact e₀

private theorem compactDualEvaluation_action (f : CompactHecke.algebra S) (y : (T).V) (v : (V₀).V) :
    ev₀ (a₀ T (compactInclusion S hS hSfin Q hQ f) y) v =
      fullDualAction (V₀).coaction (f : B⋆) (ev₀ y) v := by
  rw [compactInclusion_apply, pairAction_compact_apply]
  unfold Representations.coact
  rw [Representations.restrictedDualModule_coaction hB hQ (V₀)]
  exact LinearMap.congr_fun (restrictedDual_fullDualAction (V₀).coaction hB (f : B⋆) y) v

set_option maxHeartbeats 450000 in
private theorem localDual_action (t : (T).V) (b : H₀) :
    hact b (E (ev₀ t)) = E (ev₀ (a₀ T b t)) := by
  let hex := rationalDual_action_has_transpose V₀ hB hQ S hS hSfin b
  let A := hex.choose
  have hA := hex.choose_spec
  have ht : ev₀ (a₀ T b t) = (ev₀ t).comp A := LinearMap.ext (hA t)
  refine (Subtype.ext (LinearMap.ext fun k ↦ ?_)).trans (congrArg E ht.symm)
  exact (dualCompletion_rightMultiplier D hD hDfin S hS hSfin r hP hQ X hC hB b A hA (ev₀ t) k).symm

set_option maxHeartbeats 600000 in
/-- The local part of completed restriction of the large contragredient is the
rational contragredient of the restricted module. -/
def localDualCompletionEquiv : (T).V ≃ₗ[ℂ] Local := by
  let d : (T).V →ₗ[ℂ] Module.Dual ℂ X.V := ev₀
  let F := (E).toLinearMap.comp d
  have hF (t : (T).V) : F t ∈ Local := by
    let hex := exists_localUnit_pairAction S hS hSfin hQ T t
    refine ⟨hex.choose, fun l hl ↦ ?_⟩
    exact (localDual_action D hD hDfin S hS hSfin r hP hQ X hC hB t (e₀ l)).trans
      (congrArg F (hex.choose_spec l hl))
  refine LinearEquiv.ofBijective (F.codRestrict Local hF) ⟨?_, ?_⟩
  · intro t w h
    apply restrictedDualEvaluation_injective (V₀).coaction hB
    exact (E).injective (congrArg Subtype.val h)
  · intro v
    let φ := (E).symm v.val
    let s := v.property.choose
    have hs := v.property.choose_spec
    let f := CompactHecke.localUnit S hS s
    let A := inverseCut S hS (V₀).coaction s
    have hA (y : (T).V) (w : (V₀).V) : ev₀ (a₀ T (e₀ s) y) w = ev₀ y (A w) :=
      compactDualEvaluation_action S hS hSfin r hQ X hB f y w
    have hφ : E φ = v.val := (E).apply_symm_apply v.val
    have h : E (φ.comp A) = E φ := by
      apply Subtype.ext
      apply LinearMap.ext
      intro k
      exact (dualCompletion_rightMultiplier D hD hDfin S hS hSfin r hP hQ X hC hB (e₀ s)
        A hA φ k).trans (congrArg (fun G ↦ G.val k)
          ((congrArg (hact (e₀ s)) hφ).trans ((hs s (Finset.Subset.refl s)).trans hφ.symm)))
    let t := (compactDualOrbit S hS hSfin (V₀).coaction hB φ).val f
    have ht : ev₀ t = φ.comp A :=
      compactDualOrbit_evaluation S hS hSfin (V₀).coaction hB φ f
    refine ⟨t, Subtype.ext ?_⟩
    change E (ev₀ t) = v.val
    exact (congrArg E ht).trans (h.trans hφ)

@[simp] theorem localDualCompletionEquiv_apply (t : (T).V) (k : H) :
    ((localDualCompletionEquiv D hD hDfin S hS hSfin r hP hQ X hC hB t).val).val k =
      (E (ev₀ t)).val k := rfl

/-- The local dual completion equivalence preserves the smaller Hecke action. -/
theorem localDualCompletionEquiv_intertwines (b : H₀) (t : (T).V) :
    localDualCompletionEquiv D hD hDfin S hS hSfin r hP hQ X hC hB (a₀ T b t) =
      BalancedTensor.localAction hact e₀ (exists_left_localUnit S hS hSfin Q hQ) b
        (localDualCompletionEquiv D hD hDfin S hS hSfin r hP hQ X hC hB t) := by
  apply Subtype.ext
  exact (localDual_action D hD hDfin S hS hSfin r hP hQ X hC hB t b).symm

end ClassicalFPP.PairHecke
