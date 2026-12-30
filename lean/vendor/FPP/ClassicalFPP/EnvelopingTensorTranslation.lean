import ClassicalFPP.EnvelopingHopf

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

variable {g W : Type*} [LieRing g] [LieAlgebra ℂ g] [AddCommGroup W] [Module ℂ W]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "Δ" => envelopingCoproduct (g := g)
local notation "ε" => LieCochain.envelopingAugmentation (g := g)
local notation "S" => envelopingAntipode (g := g)

variable (ρ : UniversalEnvelopingAlgebra ℂ g →ₐ[ℂ] Module.End ℂ W)

private def evaluateAction (w : W) : U →ₗ[ℂ] W where
  toFun u := ρ u w
  map_add' a b := LinearMap.congr_fun (ρ.toLinearMap.map_add a b) w
  map_smul' c a := LinearMap.congr_fun (ρ.toLinearMap.map_smul c a) w

/-- Apply the coproduct to the enveloping factor and let the second factor act
on the coefficient after applying the given linear map. -/
def envelopingTensorTranslation (f : U →ₗ[ℂ] U) : U ⊗[ℂ] W →ₗ[ℂ] U ⊗[ℂ] W :=
  (TensorProduct.lift ρ.toLinearMap).lTensor U ∘ₗ
    (TensorProduct.assoc ℂ U U W).toLinearMap ∘ₗ
      (((f.lTensor U).comp (Δ).toLinearMap).rTensor W)

theorem envelopingTensorTranslation_tmul (f : U →ₗ[ℂ] U) (u : U) (w : W) :
    envelopingTensorTranslation ρ f (u ⊗ₜ[ℂ] w) =
      TensorProduct.map LinearMap.id ((evaluateAction ρ w).comp f) (Δ u) := by
  change (TensorProduct.lift ρ.toLinearMap).lTensor U
    ((TensorProduct.assoc ℂ U U W) (f.lTensor U (Δ u) ⊗ₜ[ℂ] w)) = _
  generalize Δ u = q
  induction q using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul]
  | tmul a b => rfl
  | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]

private def translatedProduct (f k : U →ₗ[ℂ] U) : U ⊗[ℂ] U →ₗ[ℂ] U :=
  (LinearMap.mul' ℂ U).comp (TensorProduct.map f k)

private theorem translation_comp_apply (f k : U →ₗ[ℂ] U) (u : U) (w : W) :
    envelopingTensorTranslation ρ f (envelopingTensorTranslation ρ k (u ⊗ₜ[ℂ] w)) =
      TensorProduct.map LinearMap.id ((evaluateAction ρ w).comp ((translatedProduct f k).comp (Δ).toLinearMap))
        (Δ u) := by
  have hq : ∀ q : U ⊗[ℂ] U,
      envelopingTensorTranslation ρ f
          (TensorProduct.map LinearMap.id ((evaluateAction ρ w).comp k) q) =
        TensorProduct.map LinearMap.id ((evaluateAction ρ w).comp (translatedProduct f k))
          ((TensorProduct.assoc ℂ U U U) (TensorProduct.map (Δ).toLinearMap LinearMap.id q)) := by
    intro q
    induction q using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      rw [TensorProduct.map_tmul, envelopingTensorTranslation_tmul, TensorProduct.map_tmul]
      change TensorProduct.map LinearMap.id ((evaluateAction ρ (ρ (k b) w)).comp f) (Δ a) =
        TensorProduct.map LinearMap.id ((evaluateAction ρ w).comp (translatedProduct f k))
          ((TensorProduct.assoc ℂ U U U) (Δ a ⊗ₜ[ℂ] b))
      generalize Δ a = p
      induction p using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.zero_tmul]
      | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
      | tmul c d =>
        change c ⊗ₜ[ℂ] ρ (f d) (ρ (k b) w) = c ⊗ₜ[ℂ] ρ (f d * k b) w
        rw [map_mul, Module.End.mul_apply]
  have hΔ :
      (TensorProduct.assoc ℂ U U U) (TensorProduct.map (Δ).toLinearMap LinearMap.id (Δ u)) =
        TensorProduct.map LinearMap.id (Δ).toLinearMap (Δ u) :=
    DFunLike.congr_fun (envelopingCoproduct_coassoc (g := g)) u
  rw [envelopingTensorTranslation_tmul ρ k, hq, hΔ, TensorProduct.map_map, LinearMap.id_comp]
  rfl

private theorem translation_cancel (f k : U →ₗ[ℂ] U)
    (hc : ∀ u, translatedProduct f k (Δ u) = algebraMap ℂ U (ε u)) :
    (envelopingTensorTranslation ρ f).comp (envelopingTensorTranslation ρ k) = LinearMap.id := by
  apply TensorProduct.ext'
  intro u w
  change envelopingTensorTranslation ρ f (envelopingTensorTranslation ρ k (u ⊗ₜ[ℂ] w)) = _
  rw [translation_comp_apply]
  have he : (evaluateAction ρ w).comp ((translatedProduct f k).comp (Δ).toLinearMap) =
      (LinearMap.toSpanSingleton ℂ W w).comp (ε).toLinearMap := by
    ext a
    change ρ (translatedProduct f k (Δ a)) w = (ε a) • w
    rw [hc, AlgHom.commutes]
    rfl
  have hε :
      TensorProduct.map LinearMap.id ((LinearMap.toSpanSingleton ℂ W w).comp (ε).toLinearMap) (Δ u) =
        ((Algebra.TensorProduct.rid ℂ ℂ U)
          (Algebra.TensorProduct.map (AlgHom.id ℂ U) ε (Δ u))) ⊗ₜ[ℂ] w := by
    generalize Δ u = q
    induction q using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.zero_tmul]
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
    | tmul a b =>
      change a ⊗ₜ[ℂ] ((ε b) • w) = ((ε b) • a) ⊗ₜ[ℂ] w
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  rw [he, hε, show (Algebra.TensorProduct.rid ℂ ℂ U)
    (Algebra.TensorProduct.map (AlgHom.id ℂ U) ε (Δ u)) = u from
    DFunLike.congr_fun (envelopingCoproduct_rightCounit (g := g)) u]
  rfl

/-- The coproduct translation on free enveloping tensors is inverted by
applying the antipode before letting the second factor act. -/
def envelopingTensorTranslationEquiv : U ⊗[ℂ] W ≃ₗ[ℂ] U ⊗[ℂ] W :=
  LinearEquiv.ofLinearMap (envelopingTensorTranslation ρ LinearMap.id)
    (envelopingTensorTranslation ρ S)
    (translation_cancel ρ LinearMap.id S fun u ↦ by
      simpa only [translatedProduct, LinearMap.comp_apply, LinearMap.lTensor_def]
        using envelopingCoproduct_antipodeRight u)
    (translation_cancel ρ S LinearMap.id fun u ↦ by
      simpa only [translatedProduct, LinearMap.comp_apply, LinearMap.rTensor_def]
        using envelopingCoproduct_antipodeLeft u)

@[simp] theorem envelopingTensorTranslationEquiv_toLinearMap :
    (envelopingTensorTranslationEquiv ρ).toLinearMap = envelopingTensorTranslation ρ LinearMap.id := rfl

local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "T" => envelopingTensorTranslation ρ LinearMap.id

/-- Translation of a right Lie multiplier on the enveloping factor. -/
theorem envelopingTensorTranslation_mul_ι (u : U) (x : g) (w : W) :
    T ((u * ι x) ⊗ₜ[ℂ] w) =
      ((LinearMap.mul ℂ U).flip (ι x)).rTensor W (T (u ⊗ₜ[ℂ] w)) +
        T (u ⊗ₜ[ℂ] ρ (ι x) w) := by
  have hΔ : Δ (u * ι x) = Δ u * Δ (ι x) := map_mul (Δ) u (ι x)
  simp only [envelopingTensorTranslation_tmul, LinearMap.comp_id, hΔ, envelopingCoproduct_ι]
  generalize Δ u = q
  induction q using TensorProduct.induction_on with
  | zero => simp only [zero_mul, map_zero, add_zero]
  | add a b ha hb =>
    simp only [add_mul, map_add, ha, hb]
    abel
  | tmul a b =>
    simp only [mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.rTensor_tmul, map_add]
    change (a * ι x) ⊗ₜ[ℂ] ρ b w + a ⊗ₜ[ℂ] ρ (b * ι x) w =
      (a * ι x) ⊗ₜ[ℂ] ρ b w + a ⊗ₜ[ℂ] ρ b (ρ (ι x) w)
    rw [map_mul, Module.End.mul_apply]

/-- Translation intertwines maps commuting with the coefficient action. -/
theorem envelopingTensorTranslation_coefficient (f : U →ₗ[ℂ] U) (A : W →ₗ[ℂ] W)
    (hA : ∀ u w, A (ρ u w) = ρ u (A w)) (u : U) (w : W) :
    envelopingTensorTranslation ρ f (u ⊗ₜ[ℂ] A w) =
      A.lTensor U (envelopingTensorTranslation ρ f (u ⊗ₜ[ℂ] w)) := by
  simp only [envelopingTensorTranslation_tmul]
  generalize Δ u = q
  induction q using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    change a ⊗ₜ[ℂ] ρ (f b) (A w) = a ⊗ₜ[ℂ] A (ρ (f b) w)
    rw [hA]

/-- Translation of a left Lie multiplier is the diagonal action on the tensor. -/
theorem envelopingTensorTranslation_ι_mul (u : U) (x : g) (w : W) :
    T ((ι x * u) ⊗ₜ[ℂ] w) =
      ((LinearMap.mul ℂ U) (ι x)).rTensor W (T (u ⊗ₜ[ℂ] w)) +
        (ρ (ι x)).lTensor U (T (u ⊗ₜ[ℂ] w)) := by
  have hΔ : Δ (ι x * u) = Δ (ι x) * Δ u := map_mul (Δ) (ι x) u
  simp only [envelopingTensorTranslation_tmul, LinearMap.comp_id, hΔ, envelopingCoproduct_ι]
  generalize Δ u = q
  induction q using TensorProduct.induction_on with
  | zero => simp only [mul_zero, map_zero, add_zero]
  | add a b ha hb =>
    simp only [mul_add, map_add, ha, hb]
    abel
  | tmul a b =>
    simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add]
    change (ι x * a) ⊗ₜ[ℂ] ρ b w + a ⊗ₜ[ℂ] ρ (ι x * b) w =
      (ι x * a) ⊗ₜ[ℂ] ρ b w + a ⊗ₜ[ℂ] ρ (ι x) (ρ b w)
    rw [map_mul, Module.End.mul_apply]

end ClassicalFPP

