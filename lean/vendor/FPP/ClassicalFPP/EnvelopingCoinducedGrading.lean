import SharedGK.Modules.Basic
import ClassicalFPP.EnvelopingAdjunction
import ClassicalFPP.RelativePBWLeft

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra TauCeti.UniversalEnvelopingAlgebra ModuleCat

set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.EnvelopingCoinduction

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup V] [Module ℂ V]
  (p : LieSubalgebra ℂ g) (d : p →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ
local notation "H" => envelopingCoinduced p d
local notation "D" => action p d
local notation "e" => counit p d
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ p.incl

private theorem commutator_mul_of_weights {G a b : U g} {α β : ℂ}
    (ha : G * a - a * G = α • a) (hb : G * b - b * G = β • b) :
    G * (a * b) - (a * b) * G = (α + β) • (a * b) := by
  calc
    _ = (G * a - a * G) * b + a * (G * b - b * G) := by
      simp only [sub_mul, mul_sub, mul_assoc]
      abel
    _ = _ := by rw [ha, hb, smul_mul_assoc, mul_smul_comm, add_smul]

theorem envelopingCoinduced_evaluation (a : U g) (F : H) :
    e (ρ D a F) = F a := by
  have hlift : ρ D = Algebra.lsmul ℂ ℂ H := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change ρ D (ι x) = (Algebra.lsmul ℂ ℂ H) (ι x)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  rw [hlift]
  change F (1 * a) = F a
  exact congrArg (fun u : U g ↦ F u) (one_mul a)


/-- The evaluations on ordered opposite monomials detect an
enveloping coinduced vector. -/
theorem eq_zero_of_ordered_monomial_evaluations
    {J : Type*} [LinearOrder J] {N : Submodule ℂ g} (hN : IsCompl N p.toSubmodule)
    (b : Module.Basis J ℂ N) (v : H)
    (hv : ∀ a : Multiset J, v (envelopingAntipode
      (pbwMonomial ℂ g (fun j ↦ (b j : g)) (a.sort (· ≤ ·)))) = 0) : v = 0 := by
  classical
  let K := Module.Free.ChooseBasisIndex ℂ p
  let _ : LinearOrder K := IsWellOrder.linearOrder WellOrderingRel
  let bq := Module.Free.chooseBasis ℂ p
  let E₀ := relativeLeftPBWCoordinates p hN b bq
  letI : Module (U p) V := Module.compHom V (ρ d).toRingHom
  apply CoextendScalars.ext
  apply LinearMap.ext
  intro u
  change v (u : U g) = 0
  rw [← E₀.symm_apply_apply u]
  induction E₀ u using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add a a' ha ha' => rw [map_add, map_add, ha, ha', add_zero]
  | single a y =>
    have hf := relativeLeftPBWCoordinates_factor p hN b bq a y
    rw [← hf, E₀.symm_apply_apply, eval_mul, hv, map_zero]

set_option maxHeartbeats 530000 in
/-- Opposite monomials give a separating family of evaluations for
enveloping coinduction, and their weights are the inducing scalar minus
the sums of the Lie algebra weights of the monomials. -/
theorem exists_monomial_grading_coordinates
    {J : Type*} {N : Submodule ℂ g} (hN : IsCompl N p.toSubmodule)
    (b : Module.Basis J ℂ N) (wt : J → ℂ) (T : p)
    (hb : ∀ j, ⁅(T : g), (b j : g)⁆ = wt j • (b j : g))
    (s : ℂ) (hs : ∀ v, d T v = s • v) :
    ∃ F : H →ₗ[ℂ] (List J → V), Function.Injective F ∧
      (∀ v, F v [] = e v) ∧
      (∀ v a, F (D (T : g) v) a = (s - (a.map wt).sum) • F v a) ∧
      (∀ v a, F v a = v (envelopingAntipode (pbwMonomial ℂ g (fun j ↦ (b j : g)) a))) := by
  classical
  let G : U g := ι (T : g)
  let w (a : List J) : ℂ := (a.map wt).sum
  let m (a : List J) := envelopingAntipode (pbwMonomial ℂ g (fun j ↦ (b j : g)) a)
  have hLie (j : J) : G * ι (b j : g) - ι (b j : g) * G = wt j • ι (b j : g) := by
    have h := congrArg (ι : g →ₗ⁅ℂ⁆ U g) (hb j)
    simpa only [LieHom.map_lie, map_smul, Ring.lie_def] using h
  have h₀ : m [] = 1 := by
    change envelopingAntipode (1 : U g) = 1
    simpa only [map_one] using (envelopingAntipode_algebraMap (g := g) 1)
  have hm (a : List J) : G * m a - m a * G = w a • m a := by
    induction a with
    | nil => simp only [h₀, mul_one, one_mul, sub_self, w, List.map_nil, List.sum_nil, zero_smul]
    | cons j a ha =>
      have hj : G * (-ι (b j : g)) - (-ι (b j : g)) * G = wt j • (-ι (b j : g)) := by
        calc
          _ = -(G * ι (b j : g) - ι (b j : g) * G) := by
            simp only [mul_neg, neg_mul]
            abel
          _ = _ := by rw [hLie, smul_neg]
      have he : m (j :: a) = m a * (-ι (b j : g)) := by
        change envelopingAntipode (ι (b j : g) * pbwMonomial ℂ g (fun j ↦ (b j : g)) a) = _
        rw [envelopingAntipode_mul, envelopingAntipode_ι]
      rw [he]
      simpa only [w, List.map_cons, List.sum_cons, add_comm] using
        (commutator_mul_of_weights ha hj)
  let L (a : List J) : H →ₗ[ℂ] V := (e).comp (ρ D (m a))
  let F : H →ₗ[ℂ] (List J → V) := LinearMap.pi L
  have hF (v : H) (a : List J) : F v a = v (m a) :=
    envelopingCoinduced_evaluation p d _ _
  refine ⟨F, ?_, ?_, ?_, hF⟩
  · apply (injective_iff_map_eq_zero F).mpr
    intro v hv
    have hz (a : List J) : v (m a) = 0 := (hF v a).symm.trans (congrFun hv a)
    let _ : LinearOrder J := IsWellOrder.linearOrder WellOrderingRel
    exact eq_zero_of_ordered_monomial_evaluations p d hN b v
      (fun a ↦ hz (a.sort (· ≤ ·)))
  · intro v
    rw [hF, h₀]
    rfl
  · intro v a
    rw [hF, hF, action_apply]
    have hr : m a * G = G * m a - w a • m a := by
      rw [← hm]
      abel
    change v (m a * G) = _
    rw [hr, map_sub]
    have hEv : v (w a • m a) = w a • v (m a) := by
      rw [Algebra.smul_def, ← (inc).commutes, eval_mul,
        (ρ d).commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
        Module.End.one_apply]
    have hG : G = inc (ι T) := by rw [TauCeti.UniversalEnvelopingAlgebra.map_ι]; rfl
    rw [hEv, hG, eval_mul, UniversalEnvelopingAlgebra.lift_ι_apply, hs, sub_smul]

/-- Separating linear grading coordinates for enveloping coinduction. -/
theorem exists_grading_coordinates
    {J : Type*} {N : Submodule ℂ g} (hN : IsCompl N p.toSubmodule)
    (b : Module.Basis J ℂ N) (wt : J → ℂ) (T : p)
    (hb : ∀ j, ⁅(T : g), (b j : g)⁆ = wt j • (b j : g))
    (s : ℂ) (hs : ∀ v, d T v = s • v) :
    ∃ F : H →ₗ[ℂ] (List J → V), Function.Injective F ∧
      (∀ v, F v [] = e v) ∧
      ∀ v a, F (D (T : g) v) a = (s - (a.map wt).sum) • F v a := by
  obtain ⟨F, hF, hnil, hwt, _⟩ := exists_monomial_grading_coordinates p d hN b wt T hb s hs
  exact ⟨F, hF, hnil, hwt⟩

end ClassicalFPP.EnvelopingCoinduction

