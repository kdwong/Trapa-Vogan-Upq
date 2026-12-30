import ClassicalFPP.RelativeChainCoordinates

noncomputable section

namespace ClassicalFPP.LieCochain

open scoped TensorProduct

variable {W U W' U' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W'] [Module ℂ W'] [AddCommGroup U'] [Module ℂ U']

local instance naturalChainsAddCommGroup {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (n : ℕ) : AddCommGroup (Chains A B n) :=
  TensorProduct.addCommGroup

/-- The chain map on exterior and coefficient factors. -/
def exteriorChainMap (g : W →ₗ[ℂ] W') (f : U →ₗ[ℂ] U') (n : ℕ) :
    Chains W U n →ₗ[ℂ] Chains W' U' n :=
  TensorProduct.map (exteriorPower.map n g) f

@[simp] theorem exteriorChainMap_apply (g : W →ₗ[ℂ] W') (f : U →ₗ[ℂ] U') (n : ℕ)
    (v : Fin n → W) (u : U) :
    exteriorChainMap g f n (exteriorPower.ιMulti ℂ n v ⊗ₜ[ℂ] u) =
      exteriorPower.ιMulti ℂ n (fun i ↦ g (v i)) ⊗ₜ[ℂ] f u := by
  rw [exteriorChainMap, TensorProduct.map_tmul, exteriorPower.map_apply_ιMulti]
  rfl

private theorem map_vecCons (g : W →ₗ[ℂ] W') {n : ℕ} (x : W) (v : Fin n → W) :
    (fun i ↦ g (Matrix.vecCons x v i)) = Matrix.vecCons (g x) (fun i ↦ g (v i)) := by
  funext i
  exact Fin.cases rfl (fun _ ↦ rfl) i

theorem exteriorChainMap_insertion (g : W →ₗ[ℂ] W') (f : U →ₗ[ℂ] U') (n : ℕ) (x : W) :
    (exteriorChainMap g f (n + 1)).comp (chainInsertion x n) =
      (chainInsertion (g x) n).comp (exteriorChainMap g f n) := by
  apply chainMap_ext
  intro v u
  simp only [LinearMap.comp_apply, exteriorChainMap_apply, chainInsertion_apply, map_vecCons]

variable (ρ : W →ₗ[ℂ] Module.End ℂ U) (b : W →ₗ[ℂ] W →ₗ[ℂ] W)
  (ρ' : W' →ₗ[ℂ] Module.End ℂ U') (b' : W' →ₗ[ℂ] W' →ₗ[ℂ] W')
  (g : W →ₗ[ℂ] W') (f : U →ₗ[ℂ] U')
  (hg : ∀ x y, g (b x y) = b' (g x) (g y))
  (hf : ∀ x u, f (ρ x u) = ρ' (g x) (f u))

include hg hf in
theorem exteriorChainMap_diagonal (n : ℕ) (x : W) :
    (exteriorChainMap g f n).comp (diagonalChainAction ρ b x n) =
      (diagonalChainAction ρ' b' (g x) n).comp (exteriorChainMap g f n) := by
  apply chainMap_ext
  intro v u
  have hup (i : Fin n) (w : W) :
      (fun j ↦ g (Function.update v i w j)) =
        Function.update (fun j ↦ g (v j)) i (g w) := Function.comp_update g v i w
  simp only [diagonalChainAction, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, exteriorAction_apply, TensorProduct.sum_tmul,
    map_add, map_sum, exteriorChainMap_apply, hup, hg, hf]

variable (hsk : ∀ x y, b y x = -b x y) (hsk' : ∀ x y, b' y x = -b' x y)

include hg hf hsk hsk' in
/-- A morphism intertwining the brackets and actions commutes with the exterior boundary. -/
theorem exteriorChainMap_boundary (n : ℕ) :
    (exteriorChainMap g f n).comp (boundary ρ b n) =
      (boundary ρ' b' n).comp (exteriorChainMap g f (n + 1)) := by
  apply chainMap_ext
  intro v u
  simp only [LinearMap.comp_apply, boundary_apply, exteriorChainMap_apply]
  have ha : exteriorChainMap g f n
      (actionDifferential (dualCoefficientAction ρ) (universalCochain n) v u) =
    actionDifferential (dualCoefficientAction ρ') (universalCochain n) (fun i ↦ g (v i)) (f u) := by
    simp only [actionDifferential_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      dualCoefficientAction_apply, cochainOfMap_apply, LinearMap.id_apply, map_sum, map_neg,
      map_zsmul, exteriorChainMap_apply, hf, Fin.removeNth]
    rfl
  cases n with
  | zero => exact ha
  | succ n =>
    change exteriorChainMap g f (n + 1)
      (actionDifferential (dualCoefficientAction ρ) (universalCochain (n + 1)) v u -
        bracketDifferential b (universalCochain (n + 1)) v u) =
      actionDifferential (dualCoefficientAction ρ') (universalCochain (n + 1)) (fun i ↦ g (v i)) (f u) -
        bracketDifferential b' (universalCochain (n + 1)) (fun i ↦ g (v i)) (f u)
    rw [map_sub, ha]
    simp only [bracketDifferential_apply _ hsk, bracketDifferential_apply _ hsk', LinearMap.sum_apply,
      LinearMap.smul_apply, cochainOfMap_apply, LinearMap.id_apply, map_sum, map_zsmul,
      exteriorChainMap_apply, map_vecCons, hg, Fin.removeNth]
    rfl

variable (H : Submodule ℂ W) (H' : Submodule ℂ W') (hH : H ≤ H'.comap g)

include hg hf hH in
theorem exteriorChainMap_respects_relativeRelations (n : ℕ) :
    relativeChainRelations ρ b H n ≤
      (relativeChainRelations ρ' b' H' n).comap (exteriorChainMap g f n) := by
  unfold relativeChainRelations
  refine sup_le ?_ ?_
  · rw [iSup_le_iff]
    intro x _ hw
    obtain ⟨v, rfl⟩ := hw
    have e := LinearMap.congr_fun (exteriorChainMap_diagonal ρ b ρ' b' g f hg hf n x) v
    change _ ∈ (relativeChainRelations ρ' b' H' n).comap _
    apply Submodule.mem_comap.mpr
    change exteriorChainMap g f n (diagonalChainAction ρ b (x : W) n v) ∈ _
    simp only [LinearMap.comp_apply] at e
    rw [e]
    exact (le_sup_left : (⨆ y : H', LinearMap.range (diagonalChainAction ρ' b' (y : W') n)) ≤ _)
      (le_iSup (fun y : H' ↦ LinearMap.range (diagonalChainAction ρ' b' (y : W') n))
        ⟨g x, hH x.property⟩ ⟨exteriorChainMap g f n v, rfl⟩)
  · cases n with
    | zero => exact bot_le
    | succ n =>
      change (⨆ x : H, LinearMap.range (chainInsertion (x : W) n)) ≤ _
      rw [iSup_le_iff]
      intro x _ hw
      obtain ⟨v, rfl⟩ := hw
      have e := LinearMap.congr_fun (exteriorChainMap_insertion g f n x) v
      apply Submodule.mem_comap.mpr
      change exteriorChainMap g f (n + 1) (chainInsertion (x : W) n v) ∈ _
      simp only [LinearMap.comp_apply] at e
      rw [e]
      exact (le_sup_right : horizontalChainRelations H' (n + 1) ≤ _)
        (le_iSup (fun y : H' ↦ LinearMap.range (chainInsertion (y : W') (U := U') n))
          ⟨g x, hH x.property⟩ ⟨exteriorChainMap g f n v, rfl⟩)

/-- A morphism of Lie algebra pairs with coefficients induces a map on relative chains. -/
def mapRelativeChains (n : ℕ) : RelativeChains ρ b H n →ₗ[ℂ] RelativeChains ρ' b' H' n :=
  (relativeChainRelations ρ b H n).mapQ (relativeChainRelations ρ' b' H' n)
    (exteriorChainMap g f n) (exteriorChainMap_respects_relativeRelations ρ b ρ' b' g f hg hf H H' hH n)

@[simp] theorem mapRelativeChains_mkQ (n : ℕ) (v : Chains W U n) :
    mapRelativeChains ρ b ρ' b' g f hg hf H H' hH n ((relativeChainRelations ρ b H n).mkQ v) =
      (relativeChainRelations ρ' b' H' n).mkQ (exteriorChainMap g f n v) := rfl

variable (hρ : ∀ x y u, ρ x (ρ y u) = ρ (b x y) u + ρ y (ρ x u))
  (hb : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))
  (hρ' : ∀ x y u, ρ' x (ρ' y u) = ρ' (b' x y) u + ρ' y (ρ' x u))
  (hb' : ∀ x y z, b' x (b' y z) = b' (b' x y) z + b' y (b' x z))

theorem relativeBoundary_natural (n : ℕ) :
    (mapRelativeChains ρ b ρ' b' g f hg hf H H' hH n).comp (relativeBoundary ρ b H hsk hρ hb n) =
      (relativeBoundary ρ' b' H' hsk' hρ' hb' n).comp (mapRelativeChains ρ b ρ' b' g f hg hf H H' hH (n+1)) := by
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := (relativeChainRelations ρ b H (n+1)).mkQ_surjective x
  simp only [LinearMap.comp_apply, relativeBoundary_mkQ, mapRelativeChains_mkQ]
  exact congrArg (relativeChainRelations ρ' b' H' n).mkQ
    (LinearMap.congr_fun (exteriorChainMap_boundary ρ b ρ' b' g f hg hf hsk hsk' n) v)

end ClassicalFPP.LieCochain
