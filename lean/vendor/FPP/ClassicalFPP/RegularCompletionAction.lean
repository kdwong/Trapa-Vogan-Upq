import ClassicalFPP.RegularCompletionEvaluation
import ClassicalFPP.PairRestrictionAction

noncomputable section

open TauCeti.Comodule WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct


namespace ClassicalFPP.BalancedTensor

theorem regularMap_finiteEvaluation_ext
    {A I V W : Type*} [NonUnitalRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [AddCommGroup V] [Module ℂ V] [DecidableEq I]
    (a : A →ₙₐ[ℂ] Module.End ℂ V) (unit : Finset I → A)
    (hA : ∀ k, ∃ s, ∀ t, s ⊆ t → k * unit t = k)
    (P Q : intertwiners (NonUnitalAlgHom.lmul ℂ A) a → W)
    (hP : ∃ s : Finset A, ∀ F G : intertwiners (NonUnitalAlgHom.lmul ℂ A) a, (∀ k ∈ s, F.val k = G.val k) → P F = P G)
    (hQ : ∃ s : Finset A, ∀ F G : intertwiners (NonUnitalAlgHom.lmul ℂ A) a, (∀ k ∈ s, F.val k = G.val k) → Q F = Q G)
    (hvec : ∀ v, P (regularMap a v) = Q (regularMap a v)) : P = Q := by
  classical
  obtain ⟨s, hs⟩ := hP
  obtain ⟨t, ht⟩ := hQ
  funext F
  obtain ⟨v, hv⟩ := exists_regularMap_eq_on_finset a unit hA F (s ∪ t)
  have hp := hs F (regularMap a v) (fun k hk ↦
    (hv k (Finset.mem_union.mpr (Or.inl hk))).symm)
  have hq := ht F (regularMap a v) (fun k hk ↦
    (hv k (Finset.mem_union.mpr (Or.inr hk))).symm)
  exact hp.trans ((hvec v).trans hq.symm)

end ClassicalFPP.BalancedTensor

namespace ClassicalFPP.PairHecke

universe u

variable {C ι g : Type u} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  {P : GKCoordinates C g} [P.Presentation] (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hC : AlgebraicPointsSeparate C)

local notation "ℋ" => algebra D hD hfin P hP
local notation "cr" => TauCeti.Comodule.instSelf (R := ℂ) (C := C)
local notation "hr" => CompactHecke.compactRegularCoaction D hD hfin
local notation "E" => CompactHecke.regularDensityEquiv D hD hfin i₀ h₀



/-- The enveloping algebra acts on full regular completion by right multipliers. -/
noncomputable def regularCompletionEnvelopingAction (X : Representations.{u} P) :
    UniversalEnvelopingAlgebra ℂ g →ₙₐ[ℂ]
      Module.End ℂ (RegularCompletion D hD hfin hP X) :=
  BalancedTensor.homAction (rightEnvelopingQuotientLinear D hD hfin P hP)
    (NonUnitalAlgHom.lmul ℂ ℋ) (action D hD hfin hP X)
    (fun a v b ↦ (rightEnvelopingQuotient_left D hD hfin P hP v a b).symm)
    (fun v w b ↦ (rightEnvelopingQuotient_mul D hD hfin P hP v w b).symm)

theorem regularCompletionEnvelopingAction_apply (X : Representations.{u} P)
    (v : UniversalEnvelopingAlgebra ℂ g) (F : RegularCompletion D hD hfin hP X) (h : ℋ) :
    (regularCompletionEnvelopingAction D hD hfin hP X v F).val h =
      F.val (rightEnvelopingQuotient D hD hfin P hP v h) := rfl

/-- The regular embedding intertwines the ordinary and completed enveloping actions. -/
theorem regularCompletionEnvelopingAction_regularMap (X : Representations.{u} P)
    (v : UniversalEnvelopingAlgebra ℂ g) (x : X.V) :
    regularCompletionEnvelopingAction D hD hfin hP X v
        (BalancedTensor.regularMap (action D hD hfin hP X) x) =
      BalancedTensor.regularMap (action D hD hfin hP X)
        (UniversalEnvelopingAlgebra.lift ℂ X.action v x) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  exact rightEnvelopingQuotient_action D hD hfin hP X v h x


variable (T : Representations.{u} P) [FiniteDimensional ℂ T.V] (X : Representations.{u} P)

local notation "Y" => CategoryTheory.Functor.obj
  (Representations.tensorRight (Representations.finiteDualModule hC T) hC) X
local notation "dX" => regularCompletionCoordinateHomEquiv D hD hfin i₀ h₀ hP hC X
local notation "dY" => regularCompletionCoordinateHomEquiv D hD hfin i₀ h₀ hP hC (Y)
local notation "Θ" => regularCompletionTensorDualEquiv D hD hfin i₀ h₀ hP hC T X
local notation "I" => regularHomTensorDualEquiv T.coaction X.coaction hC


local notation "ev" => LinearEquiv.trans
  (TensorProduct.comm ℂ X.V (Module.Dual ℂ T.V)) (dualTensorHomEquiv ℂ T.V X.V)


local notation "regX" => BalancedTensor.regularMap (action D hD hfin hP X)
local notation "regY" => BalancedTensor.regularMap (action D hD hfin hP (Y))


set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the inverse tensor comparison at any Hecke element depends
on finitely many evaluations of its regular-completion argument. -/
theorem regularCompletionTensorDualEquiv_symm_finiteEvaluation
    (φ : Module.Dual ℂ T.V) (h : ℋ) :
    ∃ S : Finset ℋ, ∀ F G : RegularCompletion D hD hfin hP X,
      (∀ k ∈ S, F.val k = G.val k) →
        ((Θ).symm (F ⊗ₜ[ℂ] φ)).val h = ((Θ).symm (G ⊗ₜ[ℂ] φ)).val h := by
  let _ := cr
  let _ := X.coaction
  let _ := Representations.coaction (Y)
  let _ := T.coaction
  classical
  have hunit : ∃ t : Finset ι, ∀ r : Finset ι, t ⊆ r →
      h * compactInclusion D hD hfin P hP (CompactHecke.localUnit D hD r) = h :=
    compactInclusion_rightUnit (P := P) D hD hfin hP h
  obtain ⟨t, ht⟩ := hunit
  let a : C := (E).symm (CompactHecke.localUnit D hD t)
  have he : (E) a = CompactHecke.localUnit D hD t := (E).apply_symm_apply _
  have hu : h * compactInclusion D hD hfin P hP ((E) a) = h :=
    (congrArg (fun k ↦ h * compactInclusion D hD hfin P hP k) he).trans
      (ht t (Finset.Subset.refl t))
  let b := Module.finBasis ℂ T.V
  let q (u : T.V) := compactInclusion D hD hfin P hP
    ((E) (a * matrixCoefficient (C := C) φ u))
  let S : Finset ℋ := Finset.univ.image (fun j : Fin (Module.finrank ℂ T.V) ↦ q (b j))
  refine ⟨S, fun F G hFG ↦ ?_⟩
  have hv : ((Θ).symm (F ⊗ₜ[ℂ] φ)).val
      (compactInclusion D hD hfin P hP ((E) a)) =
      ((Θ).symm (G ⊗ₜ[ℂ] φ)).val (compactInclusion D hD hfin P hP ((E) a)) := by
    apply (ev).injective
    apply b.ext
    intro j
    have h₁ := regularCompletionTensorDualEquiv_symm_tmul_eval
      D hD hfin i₀ h₀ hP hC T X F φ a (b j)
    have h₂ := regularCompletionTensorDualEquiv_symm_tmul_eval
      D hD hfin i₀ h₀ hP hC T X G φ a (b j)
    exact h₁.trans ((hFG (q (b j))
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)).trans h₂.symm)
  have h_eval (Z : RegularCompletion D hD hfin hP (Y)) :
      Z.val h = action D hD hfin hP (Y) h
        (Z.val (compactInclusion D hD hfin P hP ((E) a))) :=
    (congrArg Z.val hu).symm.trans (Z.property h (compactInclusion D hD hfin P hP ((E) a)))
  exact (h_eval ((Θ).symm (F ⊗ₜ[ℂ] φ))).trans
    ((congrArg (action D hD hfin hP (Y) h) hv).trans
      (h_eval ((Θ).symm (G ⊗ₜ[ℂ] φ))).symm)


set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse completion comparison intertwines the diagonal ambient
Lie algebra action on elementary tensors. -/
theorem regularCompletionTensorDualEquiv_symm_lie_tmul
    (x : g) (F : RegularCompletion D hD hfin hP X) (φ : Module.Dual ℂ T.V) :
    (Θ).symm
        (regularCompletionEnvelopingAction D hD hfin hP X
            (UniversalEnvelopingAlgebra.ι ℂ x) F ⊗ₜ[ℂ] φ +
          F ⊗ₜ[ℂ] (show Module.Dual ℂ T.V from (Representations.finiteDualModule hC T).action x φ)) =
      regularCompletionEnvelopingAction D hD hfin hP (Y)
        (UniversalEnvelopingAlgebra.ι ℂ x) ((Θ).symm (F ⊗ₜ[ℂ] φ)) := by
  classical
  let v := UniversalEnvelopingAlgebra.ι ℂ x
  let opX := regularCompletionEnvelopingAction D hD hfin hP X v
  let opY := regularCompletionEnvelopingAction D hD hfin hP (Y) v
  let φx := (show Module.Dual ℂ T.V from (Representations.finiteDualModule hC T).action x φ)
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  let Pfun : RegularCompletion D hD hfin hP X → Langlands.HarishChandra.GK.V (Y) :=
    fun A ↦ ((Θ).symm (opX A ⊗ₜ[ℂ] φ + A ⊗ₜ[ℂ] φx)).val h
  let Qfun : RegularCompletion D hD hfin hP X → Langlands.HarishChandra.GK.V (Y) :=
    fun A ↦ (opY ((Θ).symm (A ⊗ₜ[ℂ] φ))).val h
  have e₁ := regularCompletionTensorDualEquiv_symm_finiteEvaluation
    D hD hfin i₀ h₀ hP hC T X φ h
  let S₁ := e₁.choose
  have hs₁ := e₁.choose_spec
  have e₂ := regularCompletionTensorDualEquiv_symm_finiteEvaluation
    D hD hfin i₀ h₀ hP hC T X φx h
  let S₂ := e₂.choose
  have hs₂ := e₂.choose_spec
  have e₃ := regularCompletionTensorDualEquiv_symm_finiteEvaluation
    D hD hfin i₀ h₀ hP hC T X φ (rightEnvelopingQuotient D hD hfin P hP v h)
  let S₃ := e₃.choose
  have hs₃ := e₃.choose_spec
  have hp : ∃ S : Finset ℋ, ∀ A B : RegularCompletion D hD hfin hP X, (∀ k ∈ S, A.val k = B.val k) → Pfun A = Pfun B := by
    refine ⟨S₁.image (rightEnvelopingQuotient D hD hfin P hP v) ∪ S₂, fun A B hAB ↦ ?_⟩
    have h₁ := hs₁ (opX A) (opX B) (fun k hk ↦
      (regularCompletionEnvelopingAction_apply D hD hfin hP X v A k).trans
        ((hAB (rightEnvelopingQuotient D hD hfin P hP v k)
          (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨k, hk, rfl⟩)))).trans
            (regularCompletionEnvelopingAction_apply D hD hfin hP X v B k).symm))
    have h₂ := hs₂ A B (fun k hk ↦ hAB k (Finset.mem_union.mpr (Or.inr hk)))
    have ha := congrArg (fun Z : RegularCompletion D hD hfin hP (Y) ↦ Z.val h)
      ((Θ).symm.map_add (opX A ⊗ₜ[ℂ] φ) (A ⊗ₜ[ℂ] φx))
    have hb := congrArg (fun Z : RegularCompletion D hD hfin hP (Y) ↦ Z.val h)
      ((Θ).symm.map_add (opX B ⊗ₜ[ℂ] φ) (B ⊗ₜ[ℂ] φx))
    exact ha.trans ((congrArg₂ (fun a b : Langlands.HarishChandra.GK.V (Y) ↦ a + b) h₁ h₂).trans hb.symm)
  have hq : ∃ S : Finset ℋ, ∀ A B : RegularCompletion D hD hfin hP X, (∀ k ∈ S, A.val k = B.val k) → Qfun A = Qfun B := by
    refine ⟨S₃, fun A B hAB ↦ ?_⟩
    exact (regularCompletionEnvelopingAction_apply D hD hfin hP (Y) v
      ((Θ).symm (A ⊗ₜ[ℂ] φ)) h).trans ((hs₃ A B hAB).trans
        (regularCompletionEnvelopingAction_apply D hD hfin hP (Y) v
          ((Θ).symm (B ⊗ₜ[ℂ] φ)) h).symm)
  have hvec : ∀ z : X.V, Pfun ((regX) z) = Qfun ((regX) z) := by
    intro z
    have he := regularCompletionTensorDualEquiv_symm_regularMap_tmul
      D hD hfin i₀ h₀ hP hC T X
    have hx : opX ((regX) z) = (regX) (X.action x z) :=
      (regularCompletionEnvelopingAction_regularMap D hD hfin hP X v z).trans
        (congrArg (fun M : Module.End ℂ X.V ↦ (regX) (M z))
          (UniversalEnvelopingAlgebra.lift_ι_apply ℂ X.action x))
    have hy₀ : opY ((regY) (z ⊗ₜ[ℂ] φ)) =
        (regY) ((Representations.action (Y)) x (z ⊗ₜ[ℂ] φ)) :=
      (regularCompletionEnvelopingAction_regularMap D hD hfin hP (Y) v
        (z ⊗ₜ[ℂ] φ)).trans
        (congrArg (fun M : Module.End ℂ (Langlands.HarishChandra.GK.V (Y)) ↦ (regY) (M (z ⊗ₜ[ℂ] φ)))
          (UniversalEnvelopingAlgebra.lift_ι_apply ℂ (Representations.action (Y)) x))
    have hy : opY ((regY) (z ⊗ₜ[ℂ] φ)) =
        (regY) (X.action x z ⊗ₜ[ℂ] φ + z ⊗ₜ[ℂ] φx) :=
      hy₀.trans (congrArg (regY)
        (Representations.tensorProduct_action_tmul X (Representations.finiteDualModule hC T) hC x z φ))
    have h₁ : (Θ).symm (opX ((regX) z) ⊗ₜ[ℂ] φ) =
        (regY) (X.action x z ⊗ₜ[ℂ] φ) :=
      (congrArg (fun A : RegularCompletion D hD hfin hP X ↦ (Θ).symm (A ⊗ₜ[ℂ] φ)) hx).trans
        (he (X.action x z) φ)
    have h₂ := he z φx
    have hL := ((Θ).symm.map_add (opX ((regX) z) ⊗ₜ[ℂ] φ)
      ((regX) z ⊗ₜ[ℂ] φx)).trans
        ((congrArg₂ (fun A B : RegularCompletion D hD hfin hP (Y) ↦ A + B) h₁ h₂).trans
          ((regY).map_add (X.action x z ⊗ₜ[ℂ] φ) (z ⊗ₜ[ℂ] φx)).symm)
    have hR := (congrArg opY (he z φ)).trans hy
    exact congrArg (fun Z : RegularCompletion D hD hfin hP (Y) ↦ Z.val h) (hL.trans hR.symm)
  have heq := BalancedTensor.regularMap_finiteEvaluation_ext
    (action D hD hfin hP X)
    (fun t : Finset ι ↦ compactInclusion D hD hfin P hP (CompactHecke.localUnit D hD t))
    (compactInclusion_rightUnit (P := P) D hD hfin hP) Pfun Qfun hp hq hvec
  exact congrFun heq F

private theorem mapDiagonal {U V M : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
    (e : U ⊗[ℂ] V ≃ₗ[ℂ] M) (A : Module.End ℂ U) (B : Module.End ℂ V)
    (C : Module.End ℂ M)
    (h : ∀ u v, e (A u ⊗ₜ[ℂ] v + u ⊗ₜ[ℂ] B v) = C (e (u ⊗ₜ[ℂ] v)))
    (z : U ⊗[ℂ] V) :
    e (((TensorProduct.map A LinearMap.id + TensorProduct.map LinearMap.id B) :
      Module.End ℂ (U ⊗[ℂ] V)) z) = C (e z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul u v =>
    rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul]
    exact h u v

local notation "W" => (RegularCompletion D hD hfin hP X) ⊗[ℂ] Module.Dual ℂ T.V

set_option maxHeartbeats 425000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse tensor comparison intertwines the full diagonal Lie action. -/
theorem regularCompletionTensorDualEquiv_symm_lie (x : g) (z : W) :
    (Θ).symm
        (((TensorProduct.map
              (regularCompletionEnvelopingAction D hD hfin hP X
                (UniversalEnvelopingAlgebra.ι ℂ x)) LinearMap.id +
            TensorProduct.map LinearMap.id (show Module.End ℂ (Module.Dual ℂ T.V) from
              (Representations.finiteDualModule hC T).action x)) :
            Module.End ℂ W) z) =
      regularCompletionEnvelopingAction D hD hfin hP (Y)
        (UniversalEnvelopingAlgebra.ι ℂ x) ((Θ).symm z) :=
  mapDiagonal (U := RegularCompletion D hD hfin hP X) (V := Module.Dual ℂ T.V)
    (Θ).symm
    (regularCompletionEnvelopingAction D hD hfin hP X (UniversalEnvelopingAlgebra.ι ℂ x))
    ((Representations.finiteDualModule hC T).action x)
    (regularCompletionEnvelopingAction D hD hfin hP (Y) (UniversalEnvelopingAlgebra.ι ℂ x))
    (regularCompletionTensorDualEquiv_symm_lie_tmul D hD hfin i₀ h₀ hP hC T X x) z

end ClassicalFPP.PairHecke
