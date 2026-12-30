import ClassicalFPP.RegularCompletionAdjoint
import ClassicalFPP.AdjointPairAction

noncomputable section
open CategoryTheory TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.PairHecke
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {C ι g : Type u} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  {P : GKCoordinates C g} [P.Presentation] (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (X : Representations.{u} P)

attribute [local irreducible] regularCompletionEnvelopingAction regularCompletionAdjointTransposeFull action

local notation "ℋ" => algebra D hD hfin P hP
local notation "CX" => RegularCompletion D hD hfin hP X
local notation "Env" => regularCompletionEnvelopingAction (P := P) D hD hfin hP X
local notation "regX" => BalancedTensor.regularMap (action D hD hfin hP X)

omit [FiniteDimensional ℂ g] in
private theorem finiteEvaluation_sum {J W : Type*} [Fintype J] [AddCommMonoid W]
    (p : J → CX → W)
    (hp : ∀ j, ∃ s : Finset ℋ, ∀ F G : CX,
      (∀ h ∈ s, F.val h = G.val h) → p j F = p j G) :
    ∃ s : Finset ℋ, ∀ F G : CX,
      (∀ h ∈ s, F.val h = G.val h) → ∑ j, p j F = ∑ j, p j G := by
  classical
  choose s hs using hp
  refine ⟨Finset.univ.biUnion s, fun F G hFG ↦ ?_⟩
  exact Finset.sum_congr rfl fun j _ ↦ hs j F G fun h hh ↦
    hFG h (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hh⟩)

variable (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : C))
  (hC : AlgebraicPointsSeparate C)
  (hder : letI := P.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ C) (x : g),
      coactComponent (tangentFunctional C d) x = ⁅P.inclusion d, x⁆)

local notation "T" => Representations.adjointModule P hP hder
local instance regularCompletionAdjointFinite : FiniteDimensional ℂ (T).V :=
  inferInstanceAs (FiniteDimensional ℂ g)
local notation "Y" => CategoryTheory.Functor.obj
  (Representations.tensorRight (Representations.finiteDualModule hC (T)) hC) X
local notation "Ψ" => LinearEquiv.symm
  (regularCompletionTensorDualEquiv D hD hfin i₀ h₀ hP hC (T) X)
local notation "μ" => CategoryTheory.NatTrans.app
  (Representations.adjointActionCurried P hP hder hC) X
local notation "m" => Representations.linearMap (μ)
local notation "regY" => BalancedTensor.regularMap (action D hD hfin hP (Y))

/-- Postcomposition by the ordinary transpose of the Lie action. -/
def regularCompletionAdjointCurriedMap : CX →ₗ[ℂ] RegularCompletion D hD hfin hP (Y) where
  toFun F := ⟨(m).comp F.val, fun k h ↦
    (congrArg (m) (F.property k h)).trans
      (action_intertwines D hD hfin hP X (m) (Representations.morphism_intertwines (μ)) k (F.val h))⟩
  map_add' F G := Subtype.ext (LinearMap.ext fun h ↦ (m).map_add (F.val h) (G.val h))
  map_smul' c F := Subtype.ext (LinearMap.ext fun h ↦ (m).map_smul c (F.val h))

theorem regularCompletionAdjointCurriedMap_apply (F : CX) (h : ℋ) :
    (regularCompletionAdjointCurriedMap D hD hfin hP X hC hder F).val h = (m) (F.val h) := rfl

private theorem adjointCurried_eval (v : X.V) (x : g) :
    Representations.tensorDualEval hC (T) X ((m) v) x = X.action x v := by
  change Representations.tensorDualEval hC (T) X
    (Representations.linearMap
      ((Representations.tensorDualAdjunction hC (T)).homEquiv X X
        (Representations.adjointAction P hP hder hC X)) v) x = _
  rw [Representations.tensorDualAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact (Representations.tensorDualHomLinearEquiv_apply_eval hC (T)
    (Representations.adjointAction P hP hder hC X) v x).trans
      (Representations.adjointAction_apply P hP hder hC X v x)

private theorem adjointCurried_eq_sum {J : Type*} [Fintype J] [DecidableEq J]
    (b : Module.Basis J ℂ g) (v : X.V) :
    (m) v = ∑ j, X.action (b j) v ⊗ₜ[ℂ] b.coord j := by
  apply (Representations.tensorDualEval hC (T) X).injective
  apply b.ext
  intro k
  let E₀ := Representations.tensorDualEval hC (T) X
  let ev : ((T).V →ₗ[ℂ] X.V) →ₗ[ℂ] X.V := LinearMap.applyₗ (R := ℂ) (b k)
  have hsum := (congrArg ev
    (map_sum E₀ (fun j ↦ X.action (b j) v ⊗ₜ[ℂ] b.coord j) Finset.univ)).trans
      (map_sum ev (fun j ↦ E₀ (X.action (b j) v ⊗ₜ[ℂ] b.coord j)) Finset.univ)
  have hterms := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) ↦
    Representations.tensorDualEval_tmul hC (T) X (X.action (b j) v) (b.coord j) (b k))
  have hend : (∑ j, b.coord j (b k) • X.action (b j) v) = X.action (b k) v := by
    simp [Module.Basis.coord_apply, Finsupp.single_apply]
  exact (adjointCurried_eval hP X hC hder v (b k)).trans ((hsum.trans (hterms.trans hend)).symm)

private theorem finiteEvaluation_adj_tensorTerm (x : g) (φ : Module.Dual ℂ g) (h : ℋ) :
    ∃ s : Finset ℋ, ∀ F G : CX,
      (∀ k ∈ s, F.val k = G.val k) →
        ((Ψ) ((Env) (UniversalEnvelopingAlgebra.ι ℂ x) F ⊗ₜ[ℂ] φ)).val h =
          ((Ψ) ((Env) (UniversalEnvelopingAlgebra.ι ℂ x) G ⊗ₜ[ℂ] φ)).val h := by
  classical
  have e := regularCompletionTensorDualEquiv_symm_finiteEvaluation
    D hD hfin i₀ h₀ hP hC (T) X φ h
  let s := e.choose
  have hs := e.choose_spec
  let a := UniversalEnvelopingAlgebra.ι ℂ x
  let q : ℋ → ℋ := rightEnvelopingQuotient D hD hfin P hP a
  refine ⟨s.image q, fun F G hFG ↦ ?_⟩
  apply hs ((Env) a F) ((Env) a G)
  intro k hk
  exact (regularCompletionEnvelopingAction_apply D hD hfin hP X a F k).trans
    ((hFG (q k) (Finset.mem_image.mpr ⟨k, hk, rfl⟩)).trans
      (regularCompletionEnvelopingAction_apply D hD hfin hP X a G k).symm)


theorem regularCompletionAdjointCurriedMap_regularMap (v : X.V) :
    regularCompletionAdjointCurriedMap D hD hfin hP X hC hder ((regX) v) =
      (regY) ((m) v) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  exact action_intertwines D hD hfin hP X (m) (Representations.morphism_intertwines (μ)) h v

/-- The full adjoint transpose and coefficient transpose agree on ordinary vectors. -/
theorem regularCompletionAdjointComparison_regularMap (v : X.V) :
    (Ψ) (regularCompletionAdjointTransposeFull D hD hfin hP X ((regX) v)) =
      regularCompletionAdjointCurriedMap D hD hfin hP X hC hder ((regX) v) := by
  let b := Module.finBasis ℂ g
  have hb := regularCompletionAdjointTransposeFull_eq_sum D hD hfin hP X b ((regX) v)
  have hx (j : Fin (Module.finrank ℂ g)) :
      (Env) (UniversalEnvelopingAlgebra.ι ℂ (b j)) ((regX) v) =
        (regX) (X.action (b j) v) :=
    (regularCompletionEnvelopingAction_regularMap D hD hfin hP X
      (UniversalEnvelopingAlgebra.ι ℂ (b j)) v).trans
      (congrArg (fun a : Module.End ℂ X.V ↦ (regX) (a v))
        (UniversalEnvelopingAlgebra.lift_ι_apply ℂ X.action (b j)))
  have ht (j : Fin (Module.finrank ℂ g)) :
      (Ψ) ((Env) (UniversalEnvelopingAlgebra.ι ℂ (b j)) ((regX) v) ⊗ₜ[ℂ] b.coord j) =
        (regY) (X.action (b j) v ⊗ₜ[ℂ] b.coord j) :=
    (congrArg (fun F : CX ↦ (Ψ) (F ⊗ₜ[ℂ] b.coord j)) (hx j)).trans
      (regularCompletionTensorDualEquiv_symm_regularMap_tmul
        D hD hfin i₀ h₀ hP hC (T) X (X.action (b j) v) (b.coord j))
  calc
    _ = (Ψ) (∑ j, (Env) (UniversalEnvelopingAlgebra.ι ℂ (b j)) ((regX) v) ⊗ₜ[ℂ] b.coord j) :=
      congrArg (Ψ) hb
    _ = ∑ j, (Ψ) ((Env) (UniversalEnvelopingAlgebra.ι ℂ (b j)) ((regX) v) ⊗ₜ[ℂ] b.coord j) :=
      map_sum (Ψ) _ Finset.univ
    _ = ∑ j, (regY) (X.action (b j) v ⊗ₜ[ℂ] b.coord j) :=
      Finset.sum_congr rfl (fun j _ ↦ ht j)
    _ = (regY) (∑ j, X.action (b j) v ⊗ₜ[ℂ] b.coord j) :=
      (map_sum (regY) _ Finset.univ).symm
    _ = (regY) ((m) v) := congrArg (regY) (adjointCurried_eq_sum hP X hC hder b v).symm
    _ = _ := (regularCompletionAdjointCurriedMap_regularMap D hD hfin hP X hC hder v).symm


set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full tensor comparison identifies the transposed ambient Lie action
with postcomposition by the transposed coefficient action. -/
theorem regularCompletionAdjointComparison (F : CX) :
    (Ψ) (regularCompletionAdjointTransposeFull D hD hfin hP X F) =
      regularCompletionAdjointCurriedMap D hD hfin hP X hC hder F := by
  classical
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  let Pfun : CX → (Y).V := fun A ↦
    ((Ψ) (regularCompletionAdjointTransposeFull D hD hfin hP X A)).val h
  let Qfun : CX → (Y).V := fun A ↦
    (regularCompletionAdjointCurriedMap D hD hfin hP X hC hder A).val h
  have hp : ∃ s : Finset ℋ, ∀ A B : CX,
      (∀ k ∈ s, A.val k = B.val k) → Pfun A = Pfun B := by
    let b := Module.finBasis ℂ g
    let p : Fin (Module.finrank ℂ g) → CX → (Y).V := fun j A ↦
      ((Ψ) ((Env) (UniversalEnvelopingAlgebra.ι ℂ (b j)) A ⊗ₜ[ℂ] b.coord j)).val h
    have hpj (j : Fin (Module.finrank ℂ g)) :
        ∃ s : Finset ℋ, ∀ A B : CX,
          (∀ k ∈ s, A.val k = B.val k) → p j A = p j B :=
      finiteEvaluation_adj_tensorTerm D hD hfin hP X i₀ h₀ hC hder (b j) (b.coord j) h
    have e := finiteEvaluation_sum (D := D) (hD := hD) (hfin := hfin) (hP := hP) (X := X) p hpj
    let s := e.choose
    have hs := e.choose_spec
    have heval (A : CX) : Pfun A = ∑ j, p j A := by
      let evh : RegularCompletion D hD hfin hP (Y) →ₗ[ℂ] (Y).V :=
        (LinearMap.applyₗ (R := ℂ) h).comp (RegularCompletion D hD hfin hP (Y)).subtype
      let tmap := evh.comp (Ψ).toLinearMap
      exact (congrArg tmap (regularCompletionAdjointTransposeFull_eq_sum
        D hD hfin hP X b A)).trans
        (map_sum tmap
          (fun j ↦ (Env) (UniversalEnvelopingAlgebra.ι ℂ (b j)) A ⊗ₜ[ℂ] b.coord j) Finset.univ)
    exact ⟨s, fun A B hAB ↦ (heval A).trans ((hs A B hAB).trans (heval B).symm)⟩
  have hq : ∃ s : Finset ℋ, ∀ A B : CX,
      (∀ k ∈ s, A.val k = B.val k) → Qfun A = Qfun B := by
    refine ⟨{h}, fun A B hAB ↦ ?_⟩
    exact (regularCompletionAdjointCurriedMap_apply D hD hfin hP X hC hder A h).trans
      ((congrArg (m) (hAB h (Finset.mem_singleton_self h))).trans
        (regularCompletionAdjointCurriedMap_apply D hD hfin hP X hC hder B h).symm)
  have hv (v : X.V) : Pfun ((regX) v) = Qfun ((regX) v) :=
    congrArg (fun A : RegularCompletion D hD hfin hP (Y) ↦ A.val h)
      (regularCompletionAdjointComparison_regularMap D hD hfin hP X i₀ h₀ hC hder v)
  have heq := BalancedTensor.regularMap_finiteEvaluation_ext
    (action D hD hfin hP X)
    (fun t : Finset ι ↦ compactInclusion D hD hfin P hP (CompactHecke.localUnit D hD t))
    (compactInclusion_rightUnit (P := P) D hD hfin hP) Pfun Qfun hp hq hv
  exact congrFun heq F






end ClassicalFPP.PairHecke
