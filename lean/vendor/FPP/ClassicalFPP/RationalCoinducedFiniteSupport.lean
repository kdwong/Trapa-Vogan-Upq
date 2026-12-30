import ClassicalFPP.EnvelopingCoinducedGrading
import ClassicalFPP.RationalCoinducedInfinitesimalCharacter
import ClassicalFPP.RationalGradingFiniteSupport
import ClassicalFPP.SeparatingPointRestriction
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-! Finite support for the actual opposite monomial evaluations. -/

noncomputable section

open scoped TensorProduct

open TauCeti.Comodule LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.UniversalEnvelopingAlgebra

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.RationalCoinduction

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  (p : LieSubalgebra ℂ g) {P : GKCoordinates B g} [P.Presentation] {Q : GKCoordinates B p} [Q.Presentation]
  (Z : Representations.{u} Q) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

private abbrev coinducedObject : Representations.{u} P := coinduced.{u, u, u} p Z hP

local notation "X" => coinducedObject p Z hP
local notation "A" => toEnveloping p Z hP
local notation "D" => EnvelopingCoinduction.action p Z.action
local notation "e" => EnvelopingCoinduction.counit p Z.action

/-- The counit of rational coinduction, evaluated at the enveloping unit. -/
abbrev inducingEvaluation : (X).V →ₗ[ℂ] Z.V :=
  RationalAdjunction.counit Z hP D e LinearMap.id

theorem inducingEvaluation_intertwines :
    Representations.IntertwinesRestriction p.incl LinearMap.id (X) Z (inducingEvaluation p Z hP) :=
  RationalAdjunction.counit_intertwines Z hP D e LinearMap.id p.incl
    (EnvelopingCoinduction.counit_intertwines p Z.action)

theorem inducingEvaluation_enveloping_action (a : UniversalEnvelopingAlgebra ℂ g) (v : (X).V) :
    inducingEvaluation p Z hP (UniversalEnvelopingAlgebra.lift ℂ (X).action a v) = A v a := by
  have h := RationalAdjunction.coefficientMap_enveloping Z hP D e a v
  exact (congrArg (e) h).trans
    (EnvelopingCoinduction.envelopingCoinduced_evaluation p Z.action a (A v))

/-- If the grading comes from the compact group and acts by a scalar on
the inducing coefficient, a vector of rational coinduction has finite
support in the actual ordered opposite monomial evaluations. -/
theorem exists_opposite_monomial_evaluation
    {J : Type u} [Finite J] [LinearOrder J] {N : Submodule ℂ g} (hN : IsCompl N p.toSubmodule)
    (b : Module.Basis J ℂ N) (wt : J → ℂ) (T : p)
    (hb : ∀ j, ⁅(T : g), (b j : g)⁆ = wt j • (b j : g))
    (hwt : ∀ j, (wt j).re < 0)
    (t : AlgebraicGroupLieAlgebra ℂ B) (ht : P.inclusion t = (T : g))
    (s : ℂ) (hs : ∀ v, Z.action T v = s • v) :
    ∃ f : (X).V →ₗ[ℂ] (Multiset J →₀ Z.V), Function.Injective f ∧
      ∀ v a, f v a = A v (envelopingAntipode
        (pbwMonomial ℂ g (fun j ↦ (b j : g)) (a.sort (· ≤ ·)))) := by
  let := (X).coaction
  obtain ⟨F, hF, _, hgrade, hEval⟩ :=
    EnvelopingCoinduction.exists_monomial_grading_coordinates p Z.action hN b wt T hb s hs
  have hcomp (x : (X).V) (a : List J) :
      (F.comp A) (coactComponent (tangentFunctional B t) x) a =
        (s - (a.map wt).sum) • (F.comp A) x a := by
    have hx := (LinearMap.congr_fun ((X).differential t) x).symm
    change coactComponent (tangentFunctional B t) x = (X).action (P.inclusion t) x at hx
    have hA := RationalAdjunction.coefficientMap_enveloping Z hP D e
      (UniversalEnvelopingAlgebra.ι ℂ (T : g)) x
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply] at hA
    change A ((X).action (T : g) x) = D (T : g) (A x) at hA
    rw [LinearMap.comp_apply, hx, ht, hA]
    exact hgrade (A x) a
  let ordered (a : Multiset J) := a.sort (· ≤ ·)
  have hordered : Function.Injective ordered := by
    intro a b h
    simpa only [ordered, Multiset.sort_eq] using congrArg (fun l : List J ↦ (l : Multiset J)) h
  let L : (X).V →ₗ[ℂ] (Multiset J → Z.V) :=
    LinearMap.pi (fun a ↦ (LinearMap.proj (ordered a)).comp (F.comp A))
  have hS (v : (X).V) : (Function.support (L v)).Finite := by
    have hlist := finite_support_of_opposite_monomial_coordinates t (F.comp A)
      (hF.comp (toEnveloping_injective p Z hP)) wt hwt s hcomp v
    exact hlist.preimage hordered.injOn
  let f : (X).V →ₗ[ℂ] (Multiset J →₀ Z.V) :=
    { toFun v := Finsupp.ofSupportFinite (L v) (hS v)
      map_add' x y := Finsupp.ext (congrFun (map_add L x y))
      map_smul' a x := Finsupp.ext (congrFun (map_smul L a x)) }
  have hf (v : (X).V) (a : Multiset J) :
      f v a = A v (envelopingAntipode
        (pbwMonomial ℂ g (fun j ↦ (b j : g)) (ordered a))) :=
    hEval (A v) (ordered a)
  refine ⟨f, ?_, hf⟩
  intro x y h
  apply toEnveloping_injective p Z hP
  apply sub_eq_zero.mp
  apply EnvelopingCoinduction.eq_zero_of_ordered_monomial_evaluations p Z.action hN b
  intro a
  have he := congrArg (fun u : Multiset J →₀ Z.V ↦ u a) h
  rw [hf, hf] at he
  exact sub_eq_zero.mpr he

/-- The adjunction lift evaluates on an enveloping element by applying
that element to the source before taking the prescribed inducing evaluation. -/
theorem exists_lift_with_enveloping_evaluation
    (Y : Representations.{u} P) (f : Y.V →ₗ[ℂ] Z.V)
    (hf : Representations.IntertwinesRestriction p.incl LinearMap.id Y Z f) :
    ∃ F : Y.V →ₗ[ℂ] (X).V, Y.Intertwines (X) F ∧
      ∀ (a : UniversalEnvelopingAlgebra ℂ g) y,
        A (F y) a = f (UniversalEnvelopingAlgebra.lift ℂ Y.action a y) := by
  let L := EnvelopingCoinduction.lift p Z.action Y.action f hf.1
  obtain ⟨F, ⟨hF, he⟩, _⟩ := RationalAdjunction.existsUnique_lift Z hP D e
    LinearMap.id p.incl Y f hf
    ⟨L, ⟨EnvelopingCoinduction.lift_intertwines p Z.action Y.action f hf.1,
      LinearMap.ext (EnvelopingCoinduction.counit_lift p Z.action Y.action f hf.1)⟩,
      fun L' hL' ↦ EnvelopingCoinduction.lift_unique p Z.action Y.action f hf.1 hL'.1
        (LinearMap.congr_fun hL'.2)⟩
  have hEq : (A).comp F = L := by
    apply EnvelopingCoinduction.lift_unique p Z.action Y.action f hf.1
    · intro x y
      have h := RationalAdjunction.coefficientMap_enveloping Z hP D e
        (UniversalEnvelopingAlgebra.ι ℂ x) (F y)
      rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply] at h
      change A (F (Y.action x y)) = D x (A (F y))
      exact (congrArg (A) (hF.1 x y)).trans h
    · exact LinearMap.congr_fun he
  refine ⟨F, hF, fun a y ↦ ?_⟩
  exact (congrArg (fun h : envelopingCoinduced p Z.action ↦ h a)
    (LinearMap.congr_fun hEq y)).trans (EnvelopingCoinduction.lift_apply p Z.action Y.action f hf.1 y a)

section ProductCoordinates

variable {I J V W U S : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup S] [Module ℂ S]

local notation "E" => finsuppTensorFinsupp ℂ ℂ V W I J

private theorem right_component_eval
    (z : (I →₀ V) ⊗[ℂ] (J →₀ W)) (a : I) (b : J) (φ : Module.Dual ℂ W) :
    (LinearMap.tensorComponent (φ.comp (Finsupp.lapply b)) z) a =
      LinearMap.tensorComponent φ ((E) z (a, b)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul x y =>
    simp only [LinearMap.tensorComponent_tmul, LinearMap.comp_apply, Finsupp.lapply_apply,
      Finsupp.smul_apply, finsuppTensorFinsupp_apply]

private theorem left_component_eval
    (z : (I →₀ V) ⊗[ℂ] (J →₀ W)) (a : I) (b : J) (φ : Module.Dual ℂ V) :
    (LinearMap.tensorComponent (φ.comp (Finsupp.lapply a)) (TensorProduct.comm ℂ _ _ z)) b =
      LinearMap.tensorComponent φ (TensorProduct.comm ℂ _ _ ((E) z (a, b))) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul x y =>
    simp only [TensorProduct.comm_tmul, LinearMap.tensorComponent_tmul, LinearMap.comp_apply,
      Finsupp.lapply_apply, Finsupp.smul_apply, finsuppTensorFinsupp_apply]

/-- If all partial evaluations of a joint finitely supported function
come from the specified factor spaces, the joint function comes from
their tensor product. -/
theorem exists_tensor_of_partial_evaluations
    (f : U →ₗ[ℂ] (I →₀ V)) (g : S →ₗ[ℂ] (J →₀ W))
    (hf : Function.Injective f) (hg : Function.Injective g)
    (y : I × J →₀ V ⊗[ℂ] W)
    (hR : ∀ b (φ : Module.Dual ℂ W), ∃ u : U, ∀ a,
      f u a = LinearMap.tensorComponent φ (y (a, b)))
    (hL : ∀ a (φ : Module.Dual ℂ V), ∃ s : S, ∀ b,
      g s b = LinearMap.tensorComponent φ (TensorProduct.comm ℂ _ _ (y (a, b)))) :
    ∃ z, (E) (TensorProduct.map f g z) = y := by
  let x := (E).symm y
  have hx : (E) x = y := (E).apply_symm_apply y
  obtain ⟨z, hz⟩ := exists_tensor_preimage_of_separating_components f g hf hg
    (fun t : I × Module.Dual ℂ V ↦ t.2.comp (Finsupp.lapply t.1))
    (fun t : J × Module.Dual ℂ W ↦ t.2.comp (Finsupp.lapply t.1))
    finsupp_components_separate finsupp_components_separate x
    (fun ⟨b, φ⟩ ↦ by
      obtain ⟨u, hu⟩ := hR b φ
      exact ⟨u, Finsupp.ext fun a ↦ (hu a).trans (by rw [right_component_eval, hx])⟩)
    (fun ⟨a, φ⟩ ↦ by
      obtain ⟨s, hs⟩ := hL a φ
      exact ⟨s, Finsupp.ext fun b ↦ (hs b).trans (by rw [left_component_eval, hx])⟩)
  exact ⟨z, (congrArg (E) hz).trans hx⟩

end ProductCoordinates

end ClassicalFPP.RationalCoinduction
