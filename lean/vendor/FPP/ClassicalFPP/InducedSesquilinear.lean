import SharedGK.Modules.Basic
import ClassicalFPP.RetainedLieResults
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactLieInducedModule
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic

noncomputable section

open Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g₀ V W : Type*} [LieRing g₀] [LieAlgebra ℝ g₀]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "adj" => complexEnvelopingAdjoint g₀
local notation "D" => (W →ₗ⋆[ℂ] ℂ)

/-- Infinitesimal invariance of a mixed pairing over the real form extends
to the Hermitian adjoint identity on the enveloping algebra. -/
theorem sesquilinear_envelopingAdjoint_of_real_invariance
    (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) (σ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ W)
    (H : V →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (h : ∀ (Y : g₀) v w,
      H (π (1 ⊗ₜ[ℝ] Y) v) w + H v (σ (1 ⊗ₜ[ℝ] Y) w) = 0) :
    ∀ u v w, H (UniversalEnvelopingAlgebra.lift ℂ π u v) w =
      H v (UniversalEnvelopingAlgebra.lift ℂ σ (adj u) w) := by
  have hLie (X : 𝔤) (v : V) (w : W) :
      H (π X v) w = H v (-σ (complexificationConjugation g₀ X) w) := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY =>
      simp only [map_add, LinearMap.add_apply, map_neg, neg_add, hX, hY]
    | tmul c Y =>
      have ht (a : ℂ) : a ⊗ₜ[ℝ] Y = a • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
        simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hY : H (π (1 ⊗ₜ[ℝ] Y) v) w = H v (-σ (1 ⊗ₜ[ℝ] Y) w) := by
        simpa only [map_neg] using eq_neg_of_add_eq_zero_left (h Y v w)
      rw [complexificationConjugation_tmul, ht c, ht (conj c), map_smul, map_smul,
        LinearMap.smul_apply, LinearMap.smul_apply, map_smulₛₗ, LinearMap.smul_apply,
        ← smul_neg, map_smul, hY]
  intro u v w
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v w with
  | «ι» X =>
    simpa only [complexEnvelopingAdjoint_ι, map_neg, LinearMap.neg_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply] using hLie X v w
  | algebraMap c =>
    rw [complexEnvelopingAdjoint_algebraMap, AlgHom.commutes, AlgHom.commutes]
    simp only [
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
      map_smulₛₗ, map_smul, RingHom.id_apply]
  | add u t hu ht =>
    simp only [complexEnvelopingAdjoint_add, map_add, LinearMap.add_apply, hu, ht]
  | mul u t hu ht =>
    simp only [complexEnvelopingAdjoint_mul, map_mul, Module.End.mul_apply]
    rw [hu, ht]

/-- The full conjugate-linear dual has the enveloping action obtained by
precomposition with the adjoint of the acting element. -/
def envelopingHermitianDualAction (ρ : U →ₐ[ℂ] Module.End ℂ W) :
    U →ₐ[ℂ] Module.End ℂ D where
  toFun u :=
    { toFun := fun f ↦ f.comp (ρ (adj u))
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl }
  map_zero' := LinearMap.ext fun f ↦ LinearMap.ext fun w ↦ by
    change f (ρ (adj 0) w) = 0
    rw [complexEnvelopingAdjoint_zero, map_zero, LinearMap.zero_apply, map_zero]
  map_one' := LinearMap.ext fun f ↦ LinearMap.ext fun w ↦ by
    change f (ρ (adj 1) w) = f w
    rw [complexEnvelopingAdjoint_one, map_one, Module.End.one_apply]
  map_add' u t := LinearMap.ext fun f ↦ LinearMap.ext fun w ↦ by
    change f (ρ (adj (u + t)) w) = f (ρ (adj u) w) + f (ρ (adj t) w)
    rw [complexEnvelopingAdjoint_add, map_add, LinearMap.add_apply, map_add]
  map_mul' u t := LinearMap.ext fun f ↦ LinearMap.ext fun w ↦ by
    change f (ρ (adj (u * t)) w) = f (ρ (adj t) (ρ (adj u) w))
    rw [complexEnvelopingAdjoint_mul, map_mul, Module.End.mul_apply]
  commutes' c := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro w
    change f (ρ (adj (algebraMap ℂ U c)) w) = c * f w
    rw [complexEnvelopingAdjoint_algebraMap, ρ.commutes]
    change f (conj c • w) = c * f w
    rw [map_smulₛₗ, Complex.conj_conj, smul_eq_mul]

/-- Extension of a pairing from the inducing space to the full induced
module. The hypothesis is adjointness on the balancing relations. -/
theorem existsUnique_induced_sesquilinear
    (n : LieSubalgebra ℂ 𝔤) (d : n →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ρ : U →ₐ[ℂ] Module.End ℂ W) (b : V →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (hb : ∀ (X : n) v w, b (d X v) w = b v (ρ (adj (ι (X : 𝔤))) w)) :
    ∃! H : compactLieInducedModule n d →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ,
      (∀ v w, H (compactLieInducedGenerator n d v) w = b v w) ∧
      (∀ u x w, H (u • x) w = H x (ρ (adj u) w)) := by
  let δ := envelopingHermitianDualAction ρ
  let _ : Module U D := Module.compHom D δ.toRingHom
  let _ : IsScalarTower ℂ U D :=
    ⟨fun c u f ↦ by
      change δ (c • u) f = c • δ u f
      rw [map_smul, LinearMap.smul_apply]⟩
  let e : V →ₗ[ℂ] D :=
    LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun v w ↦ conj (b v w))
      (fun _ _ _ ↦ by simp)
      (fun c v w ↦ by
        change conj (b (c • v) w) = c * conj (b v w)
        rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_mul, Complex.conj_conj])
      (fun _ _ _ ↦ by simp)
      (fun c v w ↦ by
        change conj (b v (c • w)) = conj c * conj (b v w)
        rw [map_smul, smul_eq_mul, map_mul])
  have he (X : n) (v : V) : e (d X v) = ι (X : 𝔤) • e v := by
    apply LinearMap.ext
    intro w
    exact congrArg (starRingEnd ℂ) (hb X v w)
  obtain ⟨F, hF, _⟩ := existsUnique_compactLieInduced_lift n d e he
  let f := F.restrictScalars ℂ
  let H : compactLieInducedModule n d →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun x w ↦ conj (f x w))
      (fun _ _ _ ↦ by simp)
      (fun c x w ↦ by
        change conj (f (c • x) w) = conj c * conj (f x w)
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul])
      (fun _ _ _ ↦ by simp)
      (fun c x w ↦ by
        change conj (f x (c • w)) = c * conj (f x w)
        rw [map_smulₛₗ, smul_eq_mul, map_mul, Complex.conj_conj])
  have hgen (v : V) (w : W) : H (compactLieInducedGenerator n d v) w = b v w := by
    change conj (F (compactLieInducedGenerator n d v) w) = b v w
    rw [hF]
    exact Complex.conj_conj (b v w)
  have hadj (u : U) (x : compactLieInducedModule n d) (w : W) :
      H (u • x) w = H x (ρ (adj u) w) := by
    change conj (F (u • x) w) = conj (F x (ρ (adj u) w))
    rw [map_smul]
    rfl
  refine ⟨H, ⟨hgen, hadj⟩, fun H' hH' ↦ ?_⟩
  apply LinearMap.ext
  intro x
  have hx : x ∈ Submodule.span U (Set.range (compactLieInducedGenerator n d)) := by
    rw [compactLieInducedGenerator_span]
    trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    exact LinearMap.ext fun w ↦ (hH'.1 v w).trans (hgen v w).symm
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx =>
    exact LinearMap.ext fun w ↦ (hH'.2 a x w).trans
      ((LinearMap.congr_fun hx (ρ (adj a) w)).trans (hadj a x w).symm)

end ClassicalFPP
