import ClassicalFPP.LieChainBoundary
import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section

namespace ClassicalFPP.LieCochain

open scoped TensorProduct

variable {W U E : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup E] [Module ℂ E] {n : ℕ}

local instance relativeBaseChainsAddCommGroup (j : ℕ) : AddCommGroup (Chains W U j) :=
  TensorProduct.addCommGroup

/-- Prepending a vector to the exterior factor of a chain. -/
def chainInsertion (x : W) (n : ℕ) : Chains W U n →ₗ[ℂ] Chains W U (n + 1) :=
  (exteriorPower.alternatingMapLinearEquiv ((exteriorPower.ιMulti ℂ (n + 1)).curryLeft x)).rTensor U

@[simp] theorem chainInsertion_apply (x : W) (v : Fin n → W) (u : U) :
    chainInsertion x n (exteriorPower.ιMulti ℂ n v ⊗ₜ[ℂ] u) =
      exteriorPower.ιMulti ℂ (n + 1) (Matrix.vecCons x v) ⊗ₜ[ℂ] u := by
  rw [chainInsertion, LinearMap.rTensor_tmul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.curryLeft_apply_apply]

theorem cochainOfMap_chainInsertion (x : W) (F : Chains W U (n + 1) →ₗ[ℂ] E) :
    cochainOfMap (F.comp (chainInsertion x n)) = insert x (cochainOfMap F) := by
  apply AlternatingMap.ext
  intro v
  apply LinearMap.ext
  intro u
  simp only [cochainOfMap_apply, LinearMap.comp_apply, chainInsertion_apply,
    insert_apply, AlternatingMap.curryLeft_apply_apply]

/-- The infinitesimal action of an endomorphism on an exterior power. -/
def exteriorAction (D : Module.End ℂ W) (n : ℕ) : Module.End ℂ (⋀[ℂ]^n W) :=
  exteriorPower.alternatingMapLinearEquiv (argumentAction D n (exteriorPower.ιMulti ℂ n))

theorem exteriorAction_apply (D : Module.End ℂ W) (v : Fin n → W) :
    exteriorAction D n (exteriorPower.ιMulti ℂ n v) =
      ∑ i, exteriorPower.ιMulti ℂ n (Function.update v i (D (v i))) := by
  rw [exteriorAction, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, argumentAction_apply]

variable (ρ : W →ₗ[ℂ] Module.End ℂ U) (b : W →ₗ[ℂ] W →ₗ[ℂ] W)

/-- Diagonal infinitesimal action on the exterior and coefficient factors. -/
def diagonalChainAction (x : W) (n : ℕ) : Module.End ℂ (Chains W U n) :=
  (exteriorAction (b x) n).rTensor U + (ρ x).lTensor (⋀[ℂ]^n W)

theorem cochainOfMap_diagonalChainAction (x : W) (F : Chains W U n →ₗ[ℂ] E) :
    cochainOfMap (F.comp (diagonalChainAction ρ b x n)) =
      -(lieDerivative (dualCoefficientAction ρ) b x n (cochainOfMap F)) := by
  apply AlternatingMap.ext
  intro v
  apply LinearMap.ext
  intro u
  change F ((diagonalChainAction ρ b x n) (exteriorPower.ιMulti ℂ n v ⊗ₜ[ℂ] u)) =
    - ((dualCoefficientAction ρ x (cochainOfMap F v)) u -
      (argumentAction (b x) n (cochainOfMap F) v) u)
  simp only [diagonalChainAction, LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    exteriorAction_apply, TensorProduct.sum_tmul, map_add, map_sum, dualCoefficientAction_apply,
    argumentAction_apply, LinearMap.sum_apply, cochainOfMap_apply]
  abel

/-- The relations from inserting one vector in the smaller Lie algebra. -/
def horizontalChainRelations (H : Submodule ℂ W) : (n : ℕ) → Submodule ℂ (Chains W U n)
  | 0 => ⊥
  | n + 1 => ⨆ x : H, LinearMap.range (chainInsertion (x : W) n)

/-- The relative relations impose horizontality and diagonal infinitesimal coinvariance. -/
def relativeChainRelations (H : Submodule ℂ W) (n : ℕ) : Submodule ℂ (Chains W U n) :=
  (⨆ x : H, LinearMap.range (diagonalChainAction ρ b (x : W) n)) ⊔ horizontalChainRelations H n

variable {H : Submodule ℂ W}

theorem horizontalRelations_le_ker_iff (F : Chains W U n →ₗ[ℂ] E) :
    horizontalChainRelations H n ≤ LinearMap.ker F ↔ cochainOfMap F ∈ horizontal H n := by
  cases n with
  | zero => simp [horizontalChainRelations, horizontal]
  | succ n =>
    rw [mem_horizontal_succ_iff]
    change (⨆ x : H, LinearMap.range (chainInsertion (x : W) n)) ≤ LinearMap.ker F ↔ _
    rw [iSup_le_iff]
    apply forall_congr'
    intro x
    rw [LinearMap.range_le_ker_iff, ← cochainOfMap_chainInsertion]
    let e : (Chains W U n →ₗ[ℂ] E) ≃ₗ[ℂ] Cochain W (U →ₗ[ℂ] E) n := chainHomEquiv
    change _ = 0 ↔ e _ = 0
    exact e.map_eq_zero_iff.symm

/-- Linear maps killing the relative relations correspond exactly to relative cochains. -/
theorem relativeRelations_le_ker_iff (F : Chains W U n →ₗ[ℂ] E) :
    relativeChainRelations ρ b H n ≤ LinearMap.ker F ↔
      cochainOfMap F ∈ relativeCochains (dualCoefficientAction (E := E) ρ) b H n := by
  rw [mem_relativeCochains_iff, relativeChainRelations, sup_le_iff, horizontalRelations_le_ker_iff, iSup_le_iff]
  apply and_congr_left'
  apply forall_congr'
  intro x
  rw [LinearMap.range_le_ker_iff]
  let e : (Chains W U n →ₗ[ℂ] E) ≃ₗ[ℂ] Cochain W (U →ₗ[ℂ] E) n := chainHomEquiv
  calc
    _ ↔ e (F.comp (diagonalChainAction ρ b (x : W) n)) = 0 := e.map_eq_zero_iff.symm
    _ ↔ _ := by
      change cochainOfMap (F.comp (diagonalChainAction ρ b (x : W) n)) = 0 ↔ _
      rw [cochainOfMap_diagonalChainAction, neg_eq_zero]

variable (H)
  (hsk : ∀ x y, b y x = -b x y)
  (hρ : ∀ x y u, ρ x (ρ y u) = ρ (b x y) u + ρ y (ρ x u))
  (hb : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))

/-- Exterior chains modulo the horizontal and diagonal infinitesimal relations. -/
abbrev RelativeChains (n : ℕ) := Chains W U n ⧸ relativeChainRelations ρ b H n

local instance relativeChainsAddCommGroup (j : ℕ) : AddCommGroup (RelativeChains ρ b H j) :=
  inferInstanceAs (AddCommGroup (Chains W U j ⧸ relativeChainRelations ρ b H j))

include hsk hρ hb in
theorem boundary_respects_relativeRelations (n : ℕ) :
    relativeChainRelations ρ b H (n + 1) ≤ (relativeChainRelations ρ b H n).comap (boundary ρ b n) := by
  let q := (relativeChainRelations ρ b H n).mkQ
  let ψ : W →ₗ[ℂ] Module.End ℂ (U →ₗ[ℂ] RelativeChains ρ b H n) := dualCoefficientAction ρ
  have hq : cochainOfMap q ∈ relativeCochains ψ b H n :=
    (relativeRelations_le_ker_iff ρ b q).mp (by change _ ≤ LinearMap.ker (relativeChainRelations ρ b H n).mkQ
                                                rw [Submodule.ker_mkQ])
  have h := differential_mem_relativeCochains ψ b hsk (dualCoefficientAction_compatible ρ b hρ) hb H hq
  change differential (dualCoefficientAction ρ) b n (cochainOfMap q) ∈ _ at h
  rw [← cochainOfMap_boundary ρ b hsk] at h
  have h' := (relativeRelations_le_ker_iff ρ b (q.comp (boundary ρ b n))).mpr h
  dsimp only [q] at h'
  rwa [LinearMap.ker_comp, Submodule.ker_mkQ] at h'

/-- The exterior boundary induces the relative boundary on the quotient. -/
def relativeBoundary (n : ℕ) : RelativeChains ρ b H (n + 1) →ₗ[ℂ] RelativeChains ρ b H n :=
  (relativeChainRelations ρ b H (n + 1)).mapQ (relativeChainRelations ρ b H n) (boundary ρ b n)
    (boundary_respects_relativeRelations ρ b H hsk hρ hb n)

@[simp] theorem relativeBoundary_mkQ (n : ℕ) (v : Chains W U (n + 1)) :
    relativeBoundary ρ b H hsk hρ hb n ((relativeChainRelations ρ b H (n + 1)).mkQ v) =
      (relativeChainRelations ρ b H n).mkQ (boundary ρ b n v) := rfl

theorem relativeBoundary_square_zero (n : ℕ) :
    (relativeBoundary ρ b H hsk hρ hb n).comp (relativeBoundary ρ b H hsk hρ hb (n + 1)) = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := (relativeChainRelations ρ b H (n + 2)).mkQ_surjective x
  simp only [LinearMap.comp_apply, relativeBoundary_mkQ, LinearMap.zero_apply]
  have e := LinearMap.congr_fun (boundary_square_zero ρ b (n := n) hsk hρ hb) v
  change boundary ρ b n (boundary ρ b (n + 1) v) = 0 at e
  rw [e, map_zero]

private def quotientChainEvaluation (F : RelativeChains ρ b H n →ₗ[ℂ] E) :
    relativeCochains (dualCoefficientAction (E := E) ρ) b H n :=
  ⟨cochainOfMap (F.comp (relativeChainRelations ρ b H n).mkQ),
    (relativeRelations_le_ker_iff ρ b _).mp (by
      rw [LinearMap.ker_comp]
      intro v hv
      have e : (relativeChainRelations ρ b H n).mkQ v = 0 := by
        apply LinearMap.mem_ker.mp
        rwa [Submodule.ker_mkQ]
      exact LinearMap.mem_ker.mpr (e ▸ map_zero F))⟩

/-- Relative cochains with dual coefficients are precisely the maps out of the relative chains. -/
def relativeChainHomEquiv : (RelativeChains ρ b H n →ₗ[ℂ] E) ≃ₗ[ℂ]
    relativeCochains (dualCoefficientAction (E := E) ρ) b H n := by
  let R := relativeChainRelations ρ b H n
  let L : (RelativeChains ρ b H n →ₗ[ℂ] E) →ₗ[ℂ] relativeCochains (dualCoefficientAction (E := E) ρ) b H n :=
    { toFun := quotientChainEvaluation ρ b H
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  let e : (Chains W U n →ₗ[ℂ] E) ≃ₗ[ℂ] Cochain W (U →ₗ[ℂ] E) n := chainHomEquiv
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro F G h
    have hval := congrArg (fun f : relativeCochains (dualCoefficientAction (E := E) ρ) b H n ↦ f.val) h
    have he : F.comp R.mkQ = G.comp R.mkQ := e.injective hval
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := R.mkQ_surjective x
    exact LinearMap.congr_fun he v
  · intro f
    obtain ⟨G, hG⟩ := e.surjective f.val
    have hg : R ≤ LinearMap.ker G :=
      (relativeRelations_le_ker_iff ρ b G).mpr (by
        rw [show cochainOfMap G = f.val from hG]
        exact f.property)
    refine ⟨R.liftQ G hg, Subtype.ext ?_⟩
    change cochainOfMap ((R.liftQ G hg).comp R.mkQ) = f.val
    rw [Submodule.liftQ_mkQ]
    exact hG

/-- The relative boundary is adjoint by evaluation to the relative cochain differential. -/
theorem relativeChainHomEquiv_boundary (F : RelativeChains ρ b H n →ₗ[ℂ] E) :
    relativeChainHomEquiv ρ b H (F.comp (relativeBoundary ρ b H hsk hρ hb n)) =
      relativeDifferential (dualCoefficientAction ρ) b hsk (dualCoefficientAction_compatible ρ b hρ) hb H n
        (relativeChainHomEquiv ρ b H F) := by
  apply Subtype.ext
  change cochainOfMap ((F.comp (relativeBoundary ρ b H hsk hρ hb n)).comp
      (relativeChainRelations ρ b H (n + 1)).mkQ) =
    differential (dualCoefficientAction ρ) b n (cochainOfMap (F.comp (relativeChainRelations ρ b H n).mkQ))
  have e : (relativeBoundary ρ b H hsk hρ hb n).comp (relativeChainRelations ρ b H (n + 1)).mkQ =
      (relativeChainRelations ρ b H n).mkQ.comp (boundary ρ b n) := LinearMap.ext fun _ ↦ rfl
  rw [LinearMap.comp_assoc, e, ← LinearMap.comp_assoc, cochainOfMap_boundary ρ b hsk]


/-- The relative Chevalley–Eilenberg chain complex with coefficients in a module. -/
def relativeChainComplex : ChainComplex (ModuleCat ℂ) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of ℂ (RelativeChains ρ b H n))
    (fun n ↦ ModuleCat.ofHom (relativeBoundary ρ b H hsk hρ hb n))
    (fun n ↦ ModuleCat.hom_ext (relativeBoundary_square_zero ρ b H hsk hρ hb n))
end ClassicalFPP.LieCochain
