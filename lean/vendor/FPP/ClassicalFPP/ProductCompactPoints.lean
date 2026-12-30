import ClassicalFPP.ProductPointEquivalence

noncomputable section

open WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP

variable (A₁ A₂ : Type*) [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]

private theorem pointEquiv_fstRestriction (p : WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ)) :
    productPointEquiv A₁ A₂ (toConv (p.ofConv.comp (productCoordinateFst A₁ A₂).toAlgHom)) =
      (p, 1) := by
  apply Prod.ext
  · apply WithConv.ext
    change p.ofConv.comp ((productCoordinateFst A₁ A₂).comp
      (productCoordinateInl A₁ A₂)).toAlgHom = p.ofConv
    rw [productCoordinateFst_inl]
    rfl
  · apply WithConv.ext
    change p.ofConv.comp ((productCoordinateFst A₁ A₂).comp
      (productCoordinateInr A₁ A₂)).toAlgHom = (1 : WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ)).ofConv
    rw [productCoordinateFst_inr]
    apply AlgHom.ext
    intro x
    change p.ofConv (algebraMap ℂ (ℂ ⊗[ℝ] A₁) (Coalgebra.counit x)) =
      (1 : WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ)) x
    rw [AlgHom.commutes, AlgHom.convOne_apply]

private theorem pointEquiv_sndRestriction (p : WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ)) :
    productPointEquiv A₁ A₂ (toConv (p.ofConv.comp (productCoordinateSnd A₁ A₂).toAlgHom)) =
      (1, p) := by
  apply Prod.ext
  · apply WithConv.ext
    change p.ofConv.comp ((productCoordinateSnd A₁ A₂).comp
      (productCoordinateInl A₁ A₂)).toAlgHom = (1 : WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ)).ofConv
    rw [productCoordinateSnd_inl]
    apply AlgHom.ext
    intro x
    change p.ofConv (algebraMap ℂ (ℂ ⊗[ℝ] A₂) (Coalgebra.counit x)) =
      (1 : WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ)) x
    rw [AlgHom.commutes, AlgHom.convOne_apply]
  · apply WithConv.ext
    change p.ofConv.comp ((productCoordinateSnd A₁ A₂).comp
      (productCoordinateInr A₁ A₂)).toAlgHom = p.ofConv
    rw [productCoordinateSnd_inr]
    rfl

variable {G H : Type*} [Group G] [Group H]
  (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
  (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))

/-- The canonical compact point family of the product in Corollary 10.2. -/
def productPointHom : G × H →* WithConv ((ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) →ₐ[ℂ] ℂ) :=
  (productPointEquiv A₁ A₂).symm.toMonoidHom.comp (ε₁.prodMap ε₂)

theorem productPointHom_equiv (k : G) (l : H) :
    productPointEquiv A₁ A₂ (productPointHom A₁ A₂ ε₁ ε₂ (k, l)) = (ε₁ k, ε₂ l) :=
  (productPointEquiv A₁ A₂).apply_symm_apply _

theorem productPointHom_comp_inl (k : G) (l : H) :
    (productPointHom A₁ A₂ ε₁ ε₂ (k, l)).ofConv.comp (productCoordinateInl A₁ A₂).toAlgHom =
      (ε₁ k).ofConv :=
  congrArg (fun p => p.1.ofConv) (productPointHom_equiv A₁ A₂ ε₁ ε₂ k l)

theorem productPointHom_comp_inr (k : G) (l : H) :
    (productPointHom A₁ A₂ ε₁ ε₂ (k, l)).ofConv.comp (productCoordinateInr A₁ A₂).toAlgHom =
      (ε₂ l).ofConv :=
  congrArg (fun p => p.2.ofConv) (productPointHom_equiv A₁ A₂ ε₁ ε₂ k l)

theorem productPointHom_tmul (k : G) (l : H) (x : ℂ ⊗[ℝ] A₁) (y : ℂ ⊗[ℝ] A₂) :
    (productPointHom A₁ A₂ ε₁ ε₂ (k, l)).ofConv (productCoordinateTensorEquiv A₁ A₂ (x ⊗ₜ[ℂ] y)) =
      (ε₁ k).ofConv x * (ε₂ l).ofConv y := by
  rw [productCoordinateTensorEquiv_tmul, map_mul]
  exact congrArg₂ (fun a b : ℂ => a * b)
    (AlgHom.congr_fun (productPointHom_comp_inl A₁ A₂ ε₁ ε₂ k l) x)
    (AlgHom.congr_fun (productPointHom_comp_inr A₁ A₂ ε₁ ε₂ k l) y)

private theorem productPointHom_component (k : G) (l : H)
    (t : (ℂ ⊗[ℝ] A₁) ⊗[ℂ] (ℂ ⊗[ℝ] A₂)) :
    (productPointHom A₁ A₂ ε₁ ε₂ (k, l)).ofConv (productCoordinateTensorEquiv A₁ A₂ t) =
      (ε₁ k).ofConv (LinearMap.tensorComponent (ε₂ l).ofConv.toLinearMap t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t s ht hs => simp only [map_add, ht, hs]
  | tmul x y =>
    rw [productPointHom_tmul, LinearMap.tensorComponent_tmul]
    simp only [AlgHom.toLinearMap_apply, map_smul, smul_eq_mul, mul_comm]

theorem productPointHom_separating
    (h₁ : SeparatingPointFamily fun k => (ε₁ k).ofConv)
    (h₂ : SeparatingPointFamily fun l => (ε₂ l).ofConv) :
    SeparatingPointFamily (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
      (fun p => (productPointHom A₁ A₂ ε₁ ε₂ p).ofConv) := by
  intro a b hab
  let Γ := productCoordinateTensorEquiv A₁ A₂
  apply Γ.symm.injective
  apply tensor_eq_of_separatingPoints (B := ℂ ⊗[ℝ] A₂) (V := ℂ ⊗[ℝ] A₁)
    (fun l => (ε₂ l).ofConv) h₂
  intro l
  apply h₁
  intro k
  rw [← productPointHom_component A₁ A₂ ε₁ ε₂ k l,
    ← productPointHom_component A₁ A₂ ε₁ ε₂ k l]
  simpa only [Γ, AlgEquiv.apply_symm_apply] using hab (k, l)

theorem continuous_productPointHom [TopologicalSpace G] [TopologicalSpace H]
    (hc₁ : ∀ a, Continuous fun k => (ε₁ k).ofConv a)
    (hc₂ : ∀ b, Continuous fun l => (ε₂ l).ofConv b) (a : ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) :
    Continuous fun p => (productPointHom A₁ A₂ ε₁ ε₂ p).ofConv a := by
  obtain ⟨t, rfl⟩ := (productCoordinateTensorEquiv A₁ A₂).surjective a
  induction t using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using (continuous_const : Continuous fun _ : G × H => (0 : ℂ))
  | add t s ht hs =>
    apply (ht.add hs).congr
    intro p
    simp only [Pi.add_apply, map_add]
  | tmul x y =>
    apply (((hc₁ x).comp continuous_fst).mul ((hc₂ y).comp continuous_snd)).congr
    intro p
    exact (productPointHom_tmul A₁ A₂ ε₁ ε₂ p.1 p.2 x y).symm

theorem productPointHom_comp_fst (k : G) :
    (ε₁ k).ofConv.comp (productCoordinateFst A₁ A₂).toAlgHom =
      (productPointHom A₁ A₂ ε₁ ε₂ (k, 1)).ofConv := by
  apply WithConv.toConv_injective
  apply (productPointEquiv A₁ A₂).injective
  rw [pointEquiv_fstRestriction, productPointHom_equiv, map_one]

theorem productPointHom_comp_snd (l : H) :
    (ε₂ l).ofConv.comp (productCoordinateSnd A₁ A₂).toAlgHom =
      (productPointHom A₁ A₂ ε₁ ε₂ (1, l)).ofConv := by
  apply WithConv.toConv_injective
  apply (productPointEquiv A₁ A₂).injective
  rw [pointEquiv_sndRestriction, productPointHom_equiv, map_one]

theorem productPointHom_real
    (κ₁ : G → A₁ →ₐ[ℝ] ℝ) (κ₂ : H → A₂ →ₐ[ℝ] ℝ)
    (hκ₁ : ∀ k, (ε₁ k).ofConv = complexPoint A₁ (κ₁ k))
    (hκ₂ : ∀ l, (ε₂ l).ofConv = complexPoint A₂ (κ₂ l)) (k : G) (l : H) :
    (productPointHom A₁ A₂ ε₁ ε₂ (k, l)).ofConv =
      complexPoint (A₁ ⊗[ℝ] A₂)
        (Algebra.TensorProduct.lift (κ₁ k) (κ₂ l) (fun _ _ => Commute.all ..)) := by
  apply WithConv.toConv_injective
  apply (productPointEquiv A₁ A₂).injective
  rw [productPointHom_equiv]
  apply Prod.ext
  · apply WithConv.ext
    rw [hκ₁ k, productPointEquiv_fst]
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.ext
    intro a
    simp [productCoordinateInl, Bialgebra.unitBialgHom, complexPoint_tmul]
  · apply WithConv.ext
    rw [hκ₂ l, productPointEquiv_snd]
    apply Algebra.TensorProduct.ext_ring
    apply AlgHom.ext
    intro a
    simp [productCoordinateInr, Bialgebra.unitBialgHom, complexPoint_tmul]

end ClassicalFPP
