import ClassicalFPP.RationalCoinducedFiniteSupport
import ClassicalFPP.EnvelopingPBWPair
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

noncomputable section

set_option quotPrecheck false

open TauCeti.Comodule LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.Representations TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace ClassicalFPP.RationalCoinduction

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (p : LieSubalgebra ℂ g) {P : GKCoordinates B g} [P.Presentation] {Q : GKCoordinates B p} [Q.Presentation]
  (Z : Representations.{u} Q) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
private abbrev gradedCoinducedCoefficient : Representations.{u} P := coinduced.{u, u, u} p Z hP
local notation "X" => gradedCoinducedCoefficient p Z hP
local notation "cU" => EnvelopingCoaction.comodule P.adjoint hP
local notation "ε" => inducingEvaluation p Z hP

local instance : TauCeti.Comodule ℂ B Z.V := Z.coaction

/-- Enveloping evaluation followed by the inducing counit is rational
for the adjoint coaction on the enveloping algebra. -/
def rationalInducingEnvelopingEvaluation :
    letI := cU
    letI := (X).coaction
    letI := tensor ℂ B U (X).V
    Hom ℂ B (U ⊗[ℂ] (X).V) Z.V := by
  letI := cU
  letI := (X).coaction
  letI := tensor ℂ B U (X).V
  letI := P.adjoint
  letI := tensor ℂ B g (X).V
  let a := (X).covariance.choose
  have ha := (X).covariance.choose_spec
  have he (x : g) (v : (X).V) : (X).coact ((X).action x v) =
      (TensorProduct.lift (X).action.toLinearMap).rTensor B
        (tensorCombine (P.adjoint.coact x ⊗ₜ[ℂ] (X).coact v)) := by
    have h := (a.map_coact_apply (x ⊗ₜ[ℂ] v)).symm
    change (X).coact (a.toLinearMap (x ⊗ₜ[ℂ] v)) =
      a.toLinearMap.rTensor B (tensorCombine (P.adjoint.coact x ⊗ₜ[ℂ] (X).coact v)) at h
    rwa [ha] at h
  let ev : Hom ℂ B (U ⊗[ℂ] (X).V) (X).V :=
    ⟨TensorProduct.lift (UniversalEnvelopingAlgebra.lift ℂ (X).action).toLinearMap,
      EnvelopingCoaction.action_rational P.adjoint hP (X).coaction (X).action he⟩
  let e : Hom ℂ B (X).V Z.V := ⟨ε, (inducingEvaluation_intertwines p Z hP).2.symm⟩
  exact e.comp ev

theorem rationalInducingEnvelopingEvaluation_tmul (a : U) (v : (X).V) :
    rationalInducingEnvelopingEvaluation p Z hP (a ⊗ₜ[ℂ] v) = toEnveloping p Z hP v a := by
  change ε ((UniversalEnvelopingAlgebra.lift ℂ (X).action) a v) = _
  exact inducingEvaluation_enveloping_action p Z hP a v

/-- The inducing counit evaluates the coinduced function at the unit. -/
theorem inducingEvaluation_eq_toEnveloping_one (v : (X).V) :
    ε v = toEnveloping p Z hP v (1 : U) := by
  have h := inducingEvaluation_enveloping_action p Z hP (1 : U) v
  change ε ((UniversalEnvelopingAlgebra.lift ℂ (X).action) 1 v) = _ at h
  simpa only [map_one, Module.End.one_apply] using h

variable [FiniteDimensional ℂ g] (hB : AlgebraicPointsSeparate B)

/-- One monomial evaluation detects a nonzero joint eigenvector in
rational coinduction and computes all its eigenvalues simultaneously. -/
theorem coinduced_jointEigenvalue_eq_word
    {I : Type*} {J : Type u} {N : Submodule ℂ g} (hN : IsCompl N p.toSubmodule)
    (b : Module.Basis J ℂ N) (T : I → p) (wt : I → J → ℂ)
    (hb : ∀ i j, ⁅(T i : g), (b j : g)⁆ = wt i j • (b j : g))
    (s : I → ℂ) (hs : ∀ i v, Z.action (T i) v = s i • v)
    (r : I → ℂ) (v : (X).V) (hv : v ≠ 0) (he : ∀ i, (X).action (T i : g) v = r i • v) :
    ∃ l : List J,
      toEnveloping p Z hP v (envelopingAntipode (pbwMonomial ℂ g (fun j ↦ (b j : g)) l)) ≠ 0 ∧
        ∀ i, r i = s i - (l.map (wt i)).sum := by
  obtain ⟨F₀, hF₀, _, _, hF₀eval⟩ :=
    EnvelopingCoinduction.exists_monomial_grading_coordinates p Z.action hN b
      (fun _ ↦ 0) (0 : p) (fun _ ↦ by simp) 0 (fun _ ↦ by simp)
  let a := toEnveloping p Z hP
  obtain ⟨l, hl⟩ : ∃ l : List J, F₀ (a v) l ≠ 0 := by
    by_contra! hn
    apply hv
    apply (hF₀.comp (toEnveloping_injective p Z hP))
    change F₀ (a v) = F₀ (a 0)
    rw [map_zero, map_zero]
    exact funext hn
  refine ⟨l, ?_, fun i ↦ ?_⟩
  · rw [← hF₀eval]
    exact hl
  obtain ⟨F, _, _, hgrade, hFeval⟩ :=
    EnvelopingCoinduction.exists_monomial_grading_coordinates p Z.action hN b
      (wt i) (T i) (hb i) (s i) (hs i)
  have hFl : F (a v) l ≠ 0 := by
    rw [hFeval, ← hF₀eval]
    exact hl
  have e := RationalAdjunction.coefficientMap_enveloping Z hP
    (EnvelopingCoinduction.action p Z.action) (EnvelopingCoinduction.counit p Z.action)
    (UniversalEnvelopingAlgebra.ι ℂ (T i : g)) v
  simp only [UniversalEnvelopingAlgebra.lift_ι_apply] at e
  change a ((X).action (T i : g) v) = EnvelopingCoinduction.action p Z.action (T i : g) (a v) at e
  have ev := congrArg (fun w ↦ F w l) e
  rw [he, map_smul, map_smul, hgrade] at ev
  change r i • F (a v) l = (s i - (l.map (wt i)).sum) • F (a v) l at ev
  exact smul_left_injective ℂ hFl ev

/-- A nonzero eigenvector in rational coinduction has real grading at
least the inducing scalar if the complementary weights are negative. -/
theorem coinduced_eigenvalue_re_ge
    {J : Type u} {N : Submodule ℂ g} (hN : IsCompl N p.toSubmodule)
    (b : Module.Basis J ℂ N) (wt : J → ℂ) (T : p)
    (hb : ∀ j, ⁅(T : g), (b j : g)⁆ = wt j • (b j : g))
    (hwt : ∀ j, (wt j).re < 0)
    (s : ℂ) (hs : ∀ v, Z.action T v = s • v)
    (r : ℂ) (v : (X).V) (hv : v ≠ 0) (he : (X).action (T : g) v = r • v) :
    s.re ≤ r.re := by
  obtain ⟨l, _, h⟩ := coinduced_jointEigenvalue_eq_word p Z hP hN b
    (fun _ : Unit ↦ T) (fun _ ↦ wt) (fun _ ↦ hb) (fun _ ↦ s) (fun _ ↦ hs)
    (fun _ ↦ r) v hv (fun _ ↦ he)
  have hr : r = s - (l.map wt).sum := h ()
  have hn (L : List J) : ((L.map wt).sum).re ≤ 0 := by
    induction L with
    | nil => simp
    | cons j L ih =>
      simp only [List.map_cons, List.sum_cons, Complex.add_re]
      exact add_nonpos (hwt j).le ih
  rw [hr, Complex.sub_re]
  linarith [hn l]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
include hB in
/-- For a fixed finite compact coefficient, a single finite PBW step
detects every morphism into rational coinduction with scalar inducing
grading and strictly negative complementary weights. -/
theorem finite_compactHom_of_graded_coinduction
    {J : Type u} [Finite J] {N : Submodule ℂ g} (hN : IsCompl N p.toSubmodule)
    (b : Module.Basis J ℂ N) (wt : J → ℂ) (T : p)
    (hb : ∀ j, ⁅(T : g), (b j : g)⁆ = wt j • (b j : g)) (hwt : ∀ j, (wt j).re < 0)
    (t : AlgebraicGroupLieAlgebra ℂ B) (ht : P.inclusion t = (T : g))
    (s : ℂ) (hs : ∀ v, Z.action T v = s • v)
    (hfin : ∀ (A : Type u) [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
      (ca : TauCeti.Comodule ℂ B A), letI := ca; Module.Finite ℂ (Hom ℂ B A Z.V))
    (W : Type u) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [TauCeti.Comodule ℂ B W] :
    letI := (X).coaction
    Module.Finite ℂ (Hom ℂ B W (X).V) := by
  classical
  letI := cU
  letI := (X).coaction
  letI := tensor ℂ B U (X).V
  let A : Module.End ℂ W := coactComponent (tangentFunctional B t)
  let w (a : List J) := s - (a.map wt).sum
  let S : Set (List J) := ⋃ z ∈ {z | A.HasEigenvalue z}, {a | w a = z}
  have hS : S.Finite := A.finite_hasEigenvalue.biUnion fun z _ ↦
    finite_opposite_monomial_weight wt hwt s z
  let m (a : List J) : U := envelopingAntipode (pbwMonomial ℂ g (fun j ↦ (b j : g)) a)
  let d (a : List J) := (exists_mem_pbwFiltration ℂ g (m a)).choose
  let n := hS.toFinset.sup d
  let K := envelopingPBWSubcomodule P hP hB n
  letI := K.instComodule
  letI := tensor ℂ B K W
  letI : FiniteDimensional ℂ K := envelopingPBWSubcomodule_finite P hP hB n
  letI : Module.Finite ℂ (Hom ℂ B (K ⊗[ℂ] W) Z.V) :=
    hfin (K ⊗[ℂ] W) (tensor ℂ B K W)
  let E := rationalInducingEnvelopingEvaluation p Z hP
  let L : Hom ℂ B W (X).V →ₗ[ℂ] Hom ℂ B (K ⊗[ℂ] W) Z.V :=
    { toFun := fun f ↦ E.comp (Hom.tensorMap K.subtype f)
      map_add' := by
        intro f g
        apply Hom.toLinearMap_injective
        apply TensorProduct.ext'
        intro k w₀
        change (E.comp (Hom.tensorMap K.subtype (f + g))) (k ⊗ₜ[ℂ] w₀) =
          (E.comp (Hom.tensorMap K.subtype f) + E.comp (Hom.tensorMap K.subtype g)) (k ⊗ₜ[ℂ] w₀)
        simp only [Hom.comp_apply, Hom.tensorMap_tmul, Hom.add_apply, TensorProduct.tmul_add, map_add]
      map_smul' := by
        intro c f
        apply Hom.toLinearMap_injective
        apply TensorProduct.ext'
        intro k w₀
        change (E.comp (Hom.tensorMap K.subtype (c • f))) (k ⊗ₜ[ℂ] w₀) =
          (c • E.comp (Hom.tensorMap K.subtype f)) (k ⊗ₜ[ℂ] w₀)
        simp only [Hom.comp_apply, Hom.tensorMap_tmul, Hom.smul_apply, TensorProduct.tmul_smul, map_smul] }
  obtain ⟨F, hF, _, hgrade, hEval⟩ :=
    EnvelopingCoinduction.exists_monomial_grading_coordinates p Z.action hN b wt T hb s hs
  let Φ := F.comp (toEnveloping p Z hP)
  have hΦ : Function.Injective Φ := hF.comp (toEnveloping_injective p Z hP)
  have hweight (v : (X).V) (a : List J) :
      Φ (coactComponent (tangentFunctional B t) v) a = w a • Φ v a := by
    have he := RationalAdjunction.coefficientMap_enveloping Z hP (EnvelopingCoinduction.action p Z.action)
      (EnvelopingCoinduction.counit p Z.action) (UniversalEnvelopingAlgebra.ι ℂ (T : g)) v
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply] at he
    rw [← LinearMap.congr_fun ((X).differential t) v, ht]
    change F (toEnveloping p Z hP ((X).action (T : g) v)) a = _
    rw [he]
    exact hgrade _ a
  letI : AddCommGroup (Hom ℂ B W (X).V) := Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup (Hom ℂ B (K ⊗[ℂ] W) Z.V) := Module.addCommMonoidToAddCommGroup ℂ
  refine FiniteDimensional.of_injective L ((injective_iff_map_eq_zero L).mpr ?_)
  intro f hf
  apply Hom.ext
  intro v
  apply hΦ
  rw [Hom.zero_apply, map_zero]
  funext a
  change Φ (f v) a = 0
  by_cases ha : a ∈ S
  · have hd : d a ≤ n := Finset.le_sup (f := d) (hS.mem_toFinset.mpr ha)
    have hm : m a ∈ K := pbwFiltration_mono ℂ g hd ((exists_mem_pbwFiltration ℂ g (m a)).choose_spec)
    let u : K := ⟨m a, hm⟩
    have h := congrArg (fun F₀ : Hom ℂ B (K ⊗[ℂ] W) Z.V ↦ F₀ (u ⊗ₜ[ℂ] v)) hf
    change (E.comp (Hom.tensorMap K.subtype f)) (u ⊗ₜ[ℂ] v) = 0 at h
    rw [Hom.comp_apply, Hom.tensorMap_tmul, rationalInducingEnvelopingEvaluation_tmul] at h
    exact (hEval (toEnveloping p Z hP (f v)) a).trans h
  · have hn : ¬ A.HasEigenvalue (w a) := fun h ↦ ha (Set.mem_iUnion₂.mpr ⟨w a, h, rfl⟩)
    let d₀ : Module.End ℂ W := A - w a • 1
    have hk : LinearMap.ker d₀ = ⊥ := by
      change LinearMap.ker (A - w a • 1) = ⊥
      rw [← Module.End.eigenspace_def]
      by_contra h
      exact hn (Module.End.hasEigenvalue_iff.mpr h)
    have hsurj : Function.Surjective (⇑d₀) :=
      LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk)
    obtain ⟨y, rfl⟩ := hsurj v
    have he := differential_natural t f y
    change coactComponent (tangentFunctional B t) (f y) = f (A y) at he
    change Φ (f (A y - w a • y)) a = 0
    rw [map_sub, map_smul, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, ← he, hweight, sub_self]

end ClassicalFPP.RationalCoinduction
