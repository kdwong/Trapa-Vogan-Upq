import ClassicalFPP.RelativeLieChain
import ClassicalFPP.RelativeLieQuotient
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

noncomputable section

namespace ClassicalFPP.LieCochain

open scoped TensorProduct

variable {W U E : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup E] [Module ℂ E]

local instance chainsCoordinatesAddCommGroup {A : Type*} [AddCommGroup A] [Module ℂ A] (j : ℕ) :
    AddCommGroup (Chains A U j) := TensorProduct.addCommGroup

/-- Two maps out of exterior chains agree if they agree on exterior products tensored with coefficients. -/
theorem chainMap_ext {n : ℕ} {F G : Chains W U n →ₗ[ℂ] E}
    (h : ∀ (v : Fin n → W) (u : U),
      F (exteriorPower.ιMulti ℂ n v ⊗ₜ[ℂ] u) = G (exteriorPower.ιMulti ℂ n v ⊗ₜ[ℂ] u)) : F = G := by
  let e : (Chains W U n →ₗ[ℂ] E) ≃ₗ[ℂ] Cochain W (U →ₗ[ℂ] E) n := chainHomEquiv
  apply e.injective
  apply AlternatingMap.ext
  intro v
  apply LinearMap.ext
  exact h v

variable (H : Submodule ℂ W) (n : ℕ)

/-- The map on exterior chains induced by the quotient of the first factor. -/
def quotientChainMap : Chains W U n →ₗ[ℂ] Chains (W ⧸ H) U n :=
  (exteriorPower.map n H.mkQ).rTensor U

@[simp] theorem quotientChainMap_apply (v : Fin n → W) (u : U) :
    quotientChainMap H n (exteriorPower.ιMulti ℂ n v ⊗ₜ[ℂ] u) =
      exteriorPower.ιMulti ℂ n (fun i ↦ H.mkQ (v i)) ⊗ₜ[ℂ] u := by
  rw [quotientChainMap, LinearMap.rTensor_tmul, exteriorPower.map_apply_ιMulti]
  rfl

theorem quotientChainMap_surjective : Function.Surjective (quotientChainMap (U := U) H n) :=
  LinearMap.rTensor_surjective U (exteriorPower.map_surjective H.mkQ_surjective)

theorem cochainOfMap_comp_quotientChainMap (F : Chains (W ⧸ H) U n →ₗ[ℂ] E) :
    cochainOfMap (F.comp (quotientChainMap H n)) = (cochainOfMap F).compLinearMap H.mkQ := by
  apply AlternatingMap.ext
  intro v
  apply LinearMap.ext
  intro u
  simp only [cochainOfMap_apply, LinearMap.comp_apply, quotientChainMap_apply,
    AlternatingMap.compLinearMap_apply]

/-- The kernel of the exterior quotient map consists of the horizontal relations. -/
theorem ker_quotientChainMap :
    LinearMap.ker (quotientChainMap (U := U) H n) = horizontalChainRelations H n := by
  let T := quotientChainMap (U := U) H n
  refine le_antisymm ?_ ?_
  · let R := horizontalChainRelations (U := U) H n
    have h := (horizontalRelations_le_ker_iff (H := H) R.mkQ).mp R.ker_mkQ.ge
    obtain ⟨f, hf⟩ := (horizontalQuotientEquiv H n).surjective ⟨cochainOfMap R.mkQ, h⟩
    let e : (Chains (W ⧸ H) U n →ₗ[ℂ] (Chains W U n ⧸ R)) ≃ₗ[ℂ]
        Cochain (W ⧸ H) (U →ₗ[ℂ] (Chains W U n ⧸ R)) n := chainHomEquiv
    obtain ⟨F, hF⟩ := e.surjective f
    have hcomp : F.comp T = R.mkQ := by
      let e' : (Chains W U n →ₗ[ℂ] (Chains W U n ⧸ R)) ≃ₗ[ℂ]
          Cochain W (U →ₗ[ℂ] (Chains W U n ⧸ R)) n := chainHomEquiv
      apply e'.injective
      change cochainOfMap (F.comp (quotientChainMap H n)) = cochainOfMap R.mkQ
      rw [cochainOfMap_comp_quotientChainMap, show cochainOfMap F = f from hF]
      exact congrArg Subtype.val hf
    intro v hv
    have hz : R.mkQ v = 0 := by
      rw [← hcomp, LinearMap.comp_apply, LinearMap.mem_ker.mp hv, map_zero]
    exact R.ker_mkQ.le (LinearMap.mem_ker.mpr hz)
  · apply (horizontalRelations_le_ker_iff (H := H) T).mpr
    let f := cochainOfMap (LinearMap.id : Module.End ℂ (Chains (W ⧸ H) U n))
    have h := (horizontalQuotientEquiv H n f).property
    rw [horizontalQuotientEquiv_apply, ← cochainOfMap_comp_quotientChainMap, LinearMap.id_comp] at h
    exact h

variable (ρ : W →ₗ[ℂ] Module.End ℂ U) (b : W →ₗ[ℂ] W →ₗ[ℂ] W)
  (hH : ∀ x y : H, b (x : W) (y : W) ∈ H)

/-- The smaller Lie algebra acts on the quotient by the adjoint action. -/
def quotientAdjoint (x : H) : Module.End ℂ (W ⧸ H) :=
  H.mapQ H (b (x : W)) (fun y hy ↦ hH x ⟨y, hy⟩)

@[simp] theorem quotientAdjoint_mkQ (x : H) (v : W) :
    quotientAdjoint H b hH x (H.mkQ v) = H.mkQ (b (x : W) v) := rfl

/-- The diagonal action on the exterior power of the quotient tensored with coefficients. -/
def quotientDiagonalAction (x : H) : Module.End ℂ (Chains (W ⧸ H) U n) :=
  (exteriorAction (quotientAdjoint H b hH x) n).rTensor U + (ρ (x : W)).lTensor (⋀[ℂ]^n (W ⧸ H))

theorem quotientChainMap_diagonal (x : H) :
    (quotientChainMap H n).comp (diagonalChainAction ρ b (x : W) n) =
      (quotientDiagonalAction H n ρ b hH x).comp (quotientChainMap H n) := by
  apply chainMap_ext
  intro v u
  have hup (i : Fin n) (w : W) :
      (fun j ↦ H.mkQ (Function.update v i w j)) =
        Function.update (fun j ↦ H.mkQ (v j)) i (H.mkQ w) := Function.comp_update H.mkQ v i w
  simp only [LinearMap.comp_apply, diagonalChainAction, quotientDiagonalAction, LinearMap.add_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, exteriorAction_apply, TensorProduct.sum_tmul,
    map_add, map_sum, quotientChainMap_apply, quotientAdjoint_mkQ, hup]

/-- Coinvariance under the smaller Lie algebra in exterior quotient coordinates. -/
def quotientDiagonalRelations : Submodule ℂ (Chains (W ⧸ H) U n) :=
  ⨆ x : H, LinearMap.range (quotientDiagonalAction H n ρ b hH x)

theorem map_relativeChainRelations :
    (relativeChainRelations ρ b H n).map (quotientChainMap H n) = quotientDiagonalRelations H n ρ b hH := by
  let T := quotientChainMap (U := U) H n
  have hzero : (LinearMap.ker T).map T = ⊥ :=
    le_antisymm (Submodule.map_le_iff_le_comap.mpr le_rfl) bot_le
  rw [relativeChainRelations, Submodule.map_sup,
    ← ker_quotientChainMap (U := U) H n, hzero, sup_bot_eq,
    Submodule.map_iSup, quotientDiagonalRelations]
  congr 1
  funext x
  rw [← LinearMap.range_comp, quotientChainMap_diagonal, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (quotientChainMap_surjective (U := U) H n))]

/-- Relative chains are the diagonal coinvariants of exterior chains on the quotient. -/
def relativeChainQuotientEquiv : RelativeChains ρ b H n ≃ₗ[ℂ]
    (Chains (W ⧸ H) U n ⧸ quotientDiagonalRelations H n ρ b hH) := by
  let T := quotientChainMap (U := U) H n
  let Q := quotientDiagonalRelations H n ρ b hH
  let F := Q.mkQ.comp T
  have h : relativeChainRelations ρ b H n = LinearMap.ker F := by
    change _ = LinearMap.ker (Q.mkQ.comp T)
    rw [LinearMap.ker_comp, Q.ker_mkQ]
    change _ = (quotientDiagonalRelations H n ρ b hH).comap (quotientChainMap H n)
    rw [← map_relativeChainRelations H n ρ b hH]
    exact (Submodule.comap_map_eq_self ((ker_quotientChainMap (U := U) H n).trans_le le_sup_right)).symm
  exact (Submodule.quotEquivOfEq _ _ h).trans
    (F.quotKerEquivOfSurjective (Q.mkQ_surjective.comp (quotientChainMap_surjective H n)))

@[simp] theorem relativeChainQuotientEquiv_mkQ (v : Chains W U n) :
    relativeChainQuotientEquiv H n ρ b hH ((relativeChainRelations ρ b H n).mkQ v) =
      (quotientDiagonalRelations H n ρ b hH).mkQ (quotientChainMap H n v) := rfl

end ClassicalFPP.LieCochain
