import Upq.Aq.IsotropicDual
import ClassicalFPP.PairHermitianDualFunctor

/-! # The integral pairing of opposite principal series -/

noncomputable section
open ClassicalFPP Equiv Finset
open scoped ComplexConjugate TensorProduct Classical
namespace Upq.Aq.Pf.Isotropic
open Angular Chamber
variable {p n h : ℕ} {G : UnitaryPair p n} {σ : Perm (Fin n)}
    {γ : Weight n} {ν : Fin n → ℝ} {T M N : Representations.{0} G.pair}

open Axial RationalComodule Representations
variable {a : Axial p n h} {f : M.V →ₗ[ℂ] ℂ} {g : N.V →ₗ[ℂ] ℂ}
  (hf : Fibre.Map σ (a.units G M) (lineAction h σ γ ν) f)
  (hg : Fibre.Map σ (a.units G N) (lineAction h σ γ (-ν)) g)

local notation "I" => AllSlots n h
local notation "τ" => G.context.conjugation

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

abbrev productModule (M N : Representations.{0} G.pair) :=
  (M.conjugateModule (τ) G.algebraic.separates).tensorProduct N G.algebraic.separates

local notation "e" => ConjugateSpace.of M.V

def productLine (f : M.V →ₗ[ℂ] ℂ) (g : N.V →ₗ[ℂ] ℂ) :
    (ConjugateSpace M.V ⊗[ℂ] N.V) →ₗ[ℂ] ℂ :=
  TensorProduct.lift
    { toFun := fun x ↦ conj (f ((e).symm x)) • g
      map_add' := by intros; rw [map_add,map_add,map_add,add_smul]
      map_smul' := by intros; rw [map_smulₛₗ,map_smul,smul_eq_mul,map_mul,starRingEnd_self_apply,mul_smul]; rfl }

theorem productLine_apply (x : M.V) (y : N.V) :
    productLine f g (e x ⊗ₜ[ℂ] y) = conj (f x) * g y := by
  change conj (f ((e).symm (e x))) • g y = _
  rw [(e).symm_apply_apply,smul_eq_mul]

theorem on_product (Z : G.g) (x : M.V) (y : N.V) :
    (productModule M N).action Z (e x ⊗ₜ[ℂ] y) =
      e (M.action ((τ).lie Z) x) ⊗ₜ[ℂ] y + e x ⊗ₜ[ℂ] N.action Z y := by
  unfold productModule
  rw [tensorProduct_action_tmul,conjugateModule_action_apply]

include hf hg in
theorem product_density (i j : I) (hij : level σ i ≤ level σ j) (v : (productModule M N).V) :
    productLine f g (a.units G (productModule M N) i j v) =
    if i = j then 2 * (halfModulus σ i : ℂ) * productLine f g v else 0 := by
  change ConjugateSpace M.V ⊗[ℂ] N.V at v
  induction v using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]; simp
  | add x y hx hy => simp only [map_add,hx,hy]; split <;> simp [mul_add]
  | tmul x y =>
    obtain ⟨x,rfl⟩ := (e).surjective x
    rw [units,on_product,map_add,productLine_apply,productLine_apply]
    by_cases hn : i = j
    · subst j
      rw [if_pos rfl,productLine_apply,conjugate_diagonal hf,map_neg,← sum_weights a]
      have h := (character_iff.mp hg).diagonal i y
      rw [units] at h
      rw [h,map_mul]
      ring
    rw [if_neg hn,conjugate_off hf i j hn hij]
    have h := (character_iff.mp hg).off i j hn hij y
    rw [units] at h
    rw [h,map_zero,zero_mul,mul_zero,add_zero]

theorem product_coefficient (x : M.V) (y : N.V) :
    coefficient (productModule M N) (productLine f g) (e x ⊗ₜ[ℂ] y) =
      (τ).coordinate.equiv (coefficient M f x) * coefficient N g y := by
  apply G.separate
  intro k
  have hc (u : ℂ ⊗[ℝ] G.A₀) :
      (G.points k).ofConv ((τ).coordinate.equiv u) = conj ((G.points k).ofConv u) := by
    conv_rhs => rw [← G.real k,CoordinateConjugation.point_apply,Complex.conj_conj]
  dsimp only
  rw [coefficient_point,map_mul,hc,coefficient_point,coefficient_point]
  have eq : atPoint (G.points k).ofConv (M.conjugateModule (τ) G.algebraic.separates).coaction
      (e x) = e (atPoint (G.points k).ofConv M.coaction x) := by
    rw [conjugateModule_coaction]
    refine (conjugateCoaction_atPoint _ _ _ (G.points k) x).trans ?_
    rw [G.real]
  have h := atPoint_tensor (G.points k).ofConv (M.conjugateModule (τ) G.algebraic.separates).coaction
    N.coaction (e x) y
  have ht : atPoint (G.points k).ofConv (productModule M N).coaction (e x ⊗ₜ[ℂ] y) =
      e (atPoint (G.points k).ofConv M.coaction x) ⊗ₜ[ℂ] atPoint (G.points k).ofConv N.coaction y := by
    unfold productModule
    rw [tensorProduct_coaction]
    exact h.trans (congrArg (fun t ↦ t ⊗ₜ[ℂ] atPoint (G.points k).ofConv N.coaction y) eq)
  exact (congrArg (productLine f g) ht).trans (productLine_apply _ _)

end Upq.Aq.Pf.Isotropic
end
