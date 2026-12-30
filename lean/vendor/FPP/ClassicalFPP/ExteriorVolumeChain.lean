import ClassicalFPP.ExteriorCochainDuality
import ClassicalFPP.CartanBoundary
import ClassicalFPP.RelativeChainCoordinates

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.LieCochain

variable {W U : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]

local instance (n : ℕ) : AddCommGroup (Chains W U n) := TensorProduct.addCommGroup

private theorem ιMulti_mul_ι {j : ℕ} (a : Fin j → W) (x : W) :
    ExteriorAlgebra.ιMulti ℂ j a * ExteriorAlgebra.ι ℂ x =
      (-1 : ℂ) ^ j • (ExteriorAlgebra.ι ℂ x * ExteriorAlgebra.ιMulti ℂ j a) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, mul_assoc, ih, mul_smul_comm, ← mul_assoc]
    have h : ExteriorAlgebra.ι ℂ (a 0) * ExteriorAlgebra.ι ℂ x =
        -(ExteriorAlgebra.ι ℂ x * ExteriorAlgebra.ι ℂ (a 0)) := by
      simpa only [zero_sub] using eq_sub_of_add_eq (ExteriorAlgebra.ι_add_mul_swap (R := ℂ) (a 0) x)
    rw [h, neg_mul, pow_succ, mul_smul, neg_one_smul, smul_neg, mul_assoc]
    exact (smul_neg _ _).symm

variable (Ω : ExteriorAlgebra ℂ W →ₗ[ℂ] ℂ)

private abbrev volumeInDegree (i : ℕ) : Module.Dual ℂ (⋀[ℂ]^i W) :=
  Ω.comp (⋀[ℂ]^i W).subtype

local notation "ω" => volumeInDegree Ω

/-- The complementary pairing on chains, using the restriction of an exterior algebra
functional to the sum of the two exterior degrees. -/
def volumeChainMap (j k : ℕ) : Chains W U j →ₗ[ℂ] Cochain W U k :=
  TensorProduct.lift
    { toFun := fun x ↦
        { toFun := volumeCochain (ω (j + k)) x
          map_add' := fun u w ↦ AlternatingMap.ext fun v ↦ smul_add _ _ _
          map_smul' := fun s u ↦ AlternatingMap.ext fun v ↦ smul_comm _ s u }
      map_add' := fun x z ↦ LinearMap.ext fun u ↦ AlternatingMap.ext fun v ↦ by
        change volumeCochain (ω (j + k)) (x + z) u v =
          volumeCochain (ω (j + k)) x u v + volumeCochain (ω (j + k)) z u v
        simp only [volumeCochain_apply, LinearMap.add_apply, map_add, add_smul]
      map_smul' := fun s x ↦ LinearMap.ext fun u ↦ AlternatingMap.ext fun v ↦ by
        change volumeCochain (ω (j + k)) (s • x) u v = s • volumeCochain (ω (j + k)) x u v
        simp only [volumeCochain_apply, LinearMap.smul_apply, map_smul, smul_assoc] }

@[simp] theorem volumeChainMap_tmul (j k : ℕ) (x : ⋀[ℂ]^j W) (u : U) :
    volumeChainMap Ω j k (x ⊗ₜ[ℂ] u) = volumeCochain (ω (j + k)) x u := by
  rw [volumeChainMap, TensorProduct.lift.tmul]
  rfl

/-- Under the complementary pairing, prepending a vector corresponds to insertion
in the cochain, with the sign given by the original chain degree. -/
theorem volumeChainMap_insertion (j k : ℕ) (x : W) (ξ : Chains W U j) :
    volumeChainMap Ω (j + 1) k (chainInsertion x j ξ) =
      (-1 : ℂ) ^ j • insert x (volumeChainMap Ω j (k + 1) ξ) := by
  have h : (volumeChainMap (U := U) Ω (j + 1) k).comp (chainInsertion x j) =
      (-1 : ℂ) ^ j • (insert x).comp (volumeChainMap Ω j (k + 1)) := by
    apply chainMap_ext
    intro a u
    apply AlternatingMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, chainInsertion_apply, volumeChainMap_tmul,
      insert_apply, AlternatingMap.curryLeft_apply_apply, AlternatingMap.smul_apply, volumeCochain_apply,
      Submodule.subtype_apply, wedgeProduct_coe, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
      Matrix.cons_val_zero, Matrix.vecTail]
    change Ω ((ExteriorAlgebra.ι ℂ x * ExteriorAlgebra.ιMulti ℂ j a) * ExteriorAlgebra.ιMulti ℂ k v) • u =
      (-1 : ℂ) ^ j • Ω (ExteriorAlgebra.ιMulti ℂ j a * (ExteriorAlgebra.ι ℂ x * ExteriorAlgebra.ιMulti ℂ k v)) • u
    have hs : (-1 : ℂ)^j * (-1)^j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
    rw [← mul_assoc (ExteriorAlgebra.ιMulti ℂ j a), ιMulti_mul_ι, smul_mul_assoc, map_smul,
      smul_assoc, ← mul_smul, hs, one_smul]
  exact LinearMap.congr_fun h ξ

section Boundary

variable [FiniteDimensional ℂ W]
  (ρ : W →ₗ[ℂ] Module.End ℂ U) (b : W →ₗ[ℂ] W →ₗ[ℂ] W)

local notation "σ" => ρ - determinantCoefficientAction (E := U) b
local notation "Λ" => volumeChainMap (U := U) Ω

theorem volumeChainMap_diagonal {j k : ℕ} (hm : Module.finrank ℂ W = j + k)
    (x : W) (ξ : Chains W U j) :
    Λ j k (diagonalChainAction σ b x j ξ) = lieDerivative ρ b x k (Λ j k ξ) := by
  have h : (Λ j k).comp (diagonalChainAction σ b x j) = (lieDerivative ρ b x k).comp (Λ j k) := by
    apply chainMap_ext
    intro a u
    simp only [LinearMap.comp_apply, diagonalChainAction, LinearMap.add_apply, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, map_add, volumeChainMap_tmul]
    exact (volumeCochain_action hm (b x) (ρ x) (ω (j + k)) (exteriorPower.ιMulti ℂ j a) u).symm
  exact LinearMap.congr_fun h ξ

private theorem alternate_sign_succ (j : ℕ) : (-1 : ℂ)^j * (-1)^(j+1) = -1 := by
  rw [pow_succ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

private theorem differential_above_top {k : ℕ} (h : Module.finrank ℂ W < k + 1)
    (f : Cochain W U k) : differential ρ b k f = 0 := by
  apply AlternatingMap.ext
  intro v
  rw [AlternatingMap.zero_apply]
  apply AlternatingMap.map_linearDependent
  intro hv
  exact (not_le_of_gt h) (by simpa only [Fintype.card_fin] using hv.fintype_card_le_finrank)

/-- In complementary degrees, the boundary for the dual determinant coefficient action
corresponds to the cochain differential, with the sign of the chain degree. -/
theorem volumeChainMap_boundary (hsk : ∀ x y, b y x = -b x y) {j k : ℕ}
    (hm : Module.finrank ℂ W = j + 1 + k) (ξ : Chains W U (j + 1)) :
    Λ j (k + 1) (boundary σ b j ξ) =
      (-1 : ℂ)^(j + 1) • differential ρ b k (Λ (j + 1) k ξ) := by
  induction j generalizing k with
  | zero =>
    have core (x : W) (z : Chains W U 0) :
        Λ 0 (k + 1) (boundary σ b 0 (chainInsertion x 0 z)) =
          (-1 : ℂ)^(0 + 1 : ℕ) • differential ρ b k (Λ (0 + 1) k (chainInsertion x 0 z)) := by
      have hboundary := LinearMap.congr_fun (boundary_chainInsertion_zero σ b hsk x) z
      change boundary σ b 0 (chainInsertion x 0 z) = -diagonalChainAction σ b x 0 z at hboundary
      rw [hboundary, map_neg, volumeChainMap_diagonal Ω ρ b (by omega), volumeChainMap_insertion]
      simp only [Nat.zero_add, pow_zero, pow_one, one_smul, neg_one_smul]
      have ht := differential_above_top ρ b (by omega) (Λ 0 (k + 1) z)
      have hc := cartan ρ b hsk x (Λ 0 (k + 1) z)
      rw [ht, map_zero, zero_add] at hc
      exact congrArg Neg.neg hc.symm
    have h : (Λ 0 (k + 1)).comp (boundary σ b 0) =
        (-1 : ℂ)^(0 + 1 : ℕ) • (differential ρ b k).comp (Λ (0 + 1) k) := by
      apply chainMap_ext
      intro a u
      simpa only [LinearMap.comp_apply, LinearMap.smul_apply, chainInsertion_apply, Fin.cons_self_tail,
        Matrix.vecCons] using core (a 0) (exteriorPower.ιMulti ℂ 0 (Fin.tail a) ⊗ₜ[ℂ] u)
    exact LinearMap.congr_fun h ξ
  | succ j ih =>
    have core (x : W) (z : Chains W U (j + 1)) :
        Λ (j + 1) (k + 1) (boundary σ b (j + 1) (chainInsertion x (j + 1) z)) =
          (-1 : ℂ)^(j + 1 + 1) • differential ρ b k (Λ (j + 1 + 1) k (chainInsertion x (j + 1) z)) := by
      have hboundary := LinearMap.congr_fun (boundary_chainInsertion σ b hsk x j) z
      change boundary σ b (j + 1) (chainInsertion x (j + 1) z) +
        chainInsertion x j (boundary σ b j z) = -diagonalChainAction σ b x (j + 1) z at hboundary
      let f := Λ (j + 1) (k + 1) z
      have hc := cartan ρ b hsk x f
      calc
        _ = -lieDerivative ρ b x (k + 1) f -
            ((-1 : ℂ)^j * (-1)^(j + 1)) • insert x (differential ρ b (k + 1) f) := by
          rw [eq_sub_of_add_eq hboundary, map_sub, map_neg, volumeChainMap_diagonal Ω ρ b (by omega),
            volumeChainMap_insertion, ih (by omega), map_smul, smul_smul]
        _ = -differential ρ b k (insert x f) := by
          rw [alternate_sign_succ, neg_one_smul, ← hc]
          abel
        _ = _ := by
          rw [volumeChainMap_insertion, map_smul, smul_smul, mul_comm, alternate_sign_succ, neg_one_smul]
    have h : (Λ (j + 1) (k + 1)).comp (boundary σ b (j + 1)) =
        (-1 : ℂ)^(j + 1 + 1) • (differential ρ b k).comp (Λ (j + 1 + 1) k) := by
      apply chainMap_ext
      intro a u
      simpa only [LinearMap.comp_apply, LinearMap.smul_apply, chainInsertion_apply, Fin.cons_self_tail,
        Matrix.vecCons] using core (a 0) (exteriorPower.ιMulti ℂ (j + 1) (Fin.tail a) ⊗ₜ[ℂ] u)
    exact LinearMap.congr_fun h ξ

end Boundary

end ClassicalFPP.LieCochain
