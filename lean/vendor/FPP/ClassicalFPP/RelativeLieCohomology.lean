import ClassicalFPP.LieCochainDifferential
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Lie.OfAssociative

noncomputable section

namespace ClassicalFPP.LieCochain

open CategoryTheory

variable {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]

private theorem eq_zero_of_insert_eq_zero {n : ℕ} (f : Cochain W V (n + 1))
    (h : ∀ x : W, insert x f = 0) : f = 0 := by
  apply AlternatingMap.ext
  intro v
  have e := congrArg (fun g : Cochain W V n ↦ g (Fin.tail v)) (h (v 0))
  simpa only [insert_apply, AlternatingMap.curryLeft_apply_apply, AlternatingMap.zero_apply,
    Matrix.vecCons, Fin.cons_self_tail] using e

variable (ρ : W →ₗ[ℂ] Module.End ℂ V) (b : W →ₗ[ℂ] W →ₗ[ℂ] W)
  (hsk : ∀ (x y : W), b y x = -b x y)
  (hρ : ∀ x y v, ρ x (ρ y v) = ρ (b x y) v + ρ y (ρ x v))
  (hb : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))

include hρ hb in
theorem lieDerivative_differential (x : W) (n : ℕ) (f : Cochain W V n) :
    lieDerivative ρ b x (n + 1) (differential ρ b n f) =
      differential ρ b n (lieDerivative ρ b x n f) :=
  action_differential ρ b (ρ x) (b x) (hρ x) (hb x) f

include hsk hρ hb in
/-- The square of the Chevalley–Eilenberg differential vanishes. -/
theorem differential_square_zero (n : ℕ) (f : Cochain W V n) :
    differential ρ b (n + 1) (differential ρ b n f) = 0 := by
  induction n with
  | zero =>
    apply eq_zero_of_insert_eq_zero
    intro x
    have e := cartan ρ b hsk x (differential ρ b 0 f)
    rw [cartan_zero, lieDerivative_differential ρ b hρ hb] at e
    exact add_eq_right.mp e
  | succ n ih =>
    apply eq_zero_of_insert_eq_zero
    intro x
    have e := cartan ρ b hsk x (differential ρ b (n + 1) f)
    rw [lieDerivative_differential ρ b hρ hb] at e
    have h := congrArg (differential ρ b (n + 1)) (cartan ρ b hsk x f)
    rw [map_add, ih, add_zero] at h
    exact add_eq_right.mp (e.trans h.symm)

/-- A horizontal cochain vanishes when its first argument belongs to the subspace. -/
def horizontal (H : Submodule ℂ W) : (n : ℕ) → Submodule ℂ (Cochain W V n)
  | 0 => ⊤
  | _ + 1 => ⨅ x : H, LinearMap.ker (insert (x : W))

/-- Relative cochains are horizontal cochains annihilated by the infinitesimal action. -/
def relativeCochains (H : Submodule ℂ W) (n : ℕ) : Submodule ℂ (Cochain W V n) :=
  (⨅ x : H, LinearMap.ker (lieDerivative ρ b (x : W) n)) ⊓ horizontal H n

theorem mem_relativeCochains_iff {H : Submodule ℂ W} {n : ℕ} {f : Cochain W V n} :
    f ∈ relativeCochains ρ b H n ↔
      (∀ x : H, lieDerivative ρ b (x : W) n f = 0) ∧ f ∈ horizontal H n := by
  simp only [relativeCochains, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]

theorem mem_horizontal_succ_iff {H : Submodule ℂ W} {n : ℕ} {f : Cochain W V (n + 1)} :
    f ∈ horizontal H (n + 1) ↔ ∀ x : H, insert (x : W) f = 0 := by
  simp only [horizontal, Submodule.mem_iInf, LinearMap.mem_ker]

include hsk hρ hb in
theorem differential_mem_relativeCochains (H : Submodule ℂ W) {n : ℕ}
    {f : Cochain W V n} (hf : f ∈ relativeCochains ρ b H n) :
    differential ρ b n f ∈ relativeCochains ρ b H (n + 1) := by
  obtain ⟨hi, hh⟩ := (mem_relativeCochains_iff ρ b).mp hf
  apply (mem_relativeCochains_iff ρ b).mpr
  refine ⟨fun x ↦ ?_, mem_horizontal_succ_iff.mpr fun x ↦ ?_⟩
  · rw [lieDerivative_differential ρ b hρ hb, hi x, map_zero]
  · cases n with
    | zero => rw [cartan_zero, hi x]
    | succ n =>
      have e := cartan ρ b hsk (x : W) f
      rw [mem_horizontal_succ_iff.mp hh x, map_zero, add_zero, hi x] at e
      exact e

/-- The relative Lie algebra differential on the subspace of relative cochains. -/
def relativeDifferential (H : Submodule ℂ W) (n : ℕ) :
    relativeCochains ρ b H n →ₗ[ℂ] relativeCochains ρ b H (n + 1) :=
  ((differential ρ b n).comp (relativeCochains ρ b H n).subtype).codRestrict _
    (fun f ↦ differential_mem_relativeCochains ρ b hsk hρ hb H f.property)

section LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : Type*} [LieRing G] [LieAlgebra ℂ G] [LieRingModule G V] [LieModule ℂ G V]

private abbrev lieModuleAction : G →ₗ[ℂ] Module.End ℂ V := (LieModule.toEnd ℂ G V).toLinearMap
private abbrev lieBracket : G →ₗ[ℂ] G →ₗ[ℂ] G := (LieAlgebra.ad ℂ G).toLinearMap

local notation "ρG" => lieModuleAction (G := G) (V := V)
local notation "bG" => lieBracket (G := G)

/-- The relative Chevalley–Eilenberg cochain complex of a Lie algebra and a Lie subalgebra. -/
def relativeComplex (H : LieSubalgebra ℂ G) : CochainComplex (ModuleCat ℂ) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of ℂ (relativeCochains ρG bG H.toSubmodule n))
    (fun n ↦ ModuleCat.ofHom (relativeDifferential ρG bG
      (fun x y ↦ (lie_skew y x).symm) (fun x y v ↦ leibniz_lie x y v)
      (fun x y z ↦ leibniz_lie x y z) H.toSubmodule n))
    (fun n ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      apply Subtype.ext
      exact differential_square_zero ρG bG
        (fun x y ↦ (lie_skew y x).symm) (fun x y v ↦ leibniz_lie x y v)
        (fun x y z ↦ leibniz_lie x y z) n f.val)

end LieAlgebra

end ClassicalFPP.LieCochain
