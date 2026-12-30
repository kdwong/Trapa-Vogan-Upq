import ClassicalFPP.SectionFourReductiveProductHermitian
import ClassicalFPP.ProductRationalIsotypic
import ClassicalFPP.CompactTypeInflation

/-! Opposite-sign compact-type witnesses for rational products of
algebraic pairs. Neither factor Lie algebra is required to be semisimple. -/

noncomputable section
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option maxHeartbeats 900000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

universe u

section RationalTransport

variable {A U V : Type*} [CommRing A] [HopfAlgebra ℝ A]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- A rational morphism sends a full compact isotypic space into the
corresponding full isotypic space, retaining all multiplicities. -/
theorem rationalCompactType_isotypic_map_le
    (c : RationalRepresentation A U) (d : RationalRepresentation A V)
    (E : letI := c; letI := d; Hom ℂ (ℂ ⊗[ℝ] A) U V)
    (τ : CompactType A) :
    (τ.isotypic c).map E.toLinearMap ≤ τ.isotypic d := by
  letI := τ.action
  letI := c
  letI := d
  rw [CompactType.isotypic, Submodule.map_iSup]
  refine iSup_le fun f ↦ ?_
  apply le_iSup_of_le (E.comp f)
  change (LinearMap.range f.toLinearMap).map E.toLinearMap ≤
    LinearMap.range (E.toLinearMap.comp f.toLinearMap)
  rw [LinearMap.range_comp]

/-- A nonzero vector in the full rational isotypic space establishes
occurrence of the specified compact type. -/
theorem rationalCompactType_occurs_of_isotypic_ne_zero
    (c : RationalRepresentation A U) (τ : CompactType A)
    {v : U} (hv : v ∈ τ.isotypic c) (hne : v ≠ 0) : τ.Occurs c := by
  by_contra h
  exact hne (by simpa only [τ.isotypic_eq_bot_of_absent c h, Submodule.mem_bot] using hv)

/-- An injective coordinate coalgebra map preserves the actual compact
types and the two prescribed opposite-sign witnesses. -/
theorem rationalCompactType_opposite_signs_corestrict
    {B : Type*} [CommRing B] [HopfAlgebra ℝ B]
    (φ : (ℂ ⊗[ℝ] A) →ₗc[ℂ] (ℂ ⊗[ℝ] B)) (hφ : Function.Injective φ)
    (c : RationalRepresentation A U) (τ σ : CompactType A)
    (H : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ)
    {v w : U} (hv : v ∈ τ.isotypic c) (hw : w ∈ σ.isotypic c)
    (hsign : (H v v).re * (H w w).re < 0) :
    v ∈ (corestrictCompactType φ hφ τ).isotypic (corestrictRationalComodule φ c) ∧
    w ∈ (corestrictCompactType φ hφ σ).isotypic (corestrictRationalComodule φ c) ∧
    (H v v).re * (H w w).re < 0 := by
  simpa only [compactType_isotypic_corestrict_eq] using And.intro hv (And.intro hw hsign)

end RationalTransport

section ProductTypes

variable {A₁ A₂ : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]

/-- The rational action of `θ` is isomorphic to the external tensor
product of the two specified rational compact-type actions. -/
def IsRationalProductCompactType (τ : CompactType A₁) (σ : CompactType A₂)
    (θ : CompactType (A₁ ⊗[ℝ] A₂)) : Prop :=
  letI := productRationalTensor τ.action σ.action
  letI := θ.action
  ∃ F : Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
    ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ)) (Fin θ.dim → ℂ),
    Function.Bijective F

/-- Every pair of rational compact types has an actual rational product
compact type, with its tensor isomorphism retained. -/
theorem exists_rationalProductCompactType
    {G H : Type*} [Group G] [Group H]
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε₁ : SeparatingPointFamily fun k ↦ (ε₁ k).ofConv)
    (hε₂ : SeparatingPointFamily fun l ↦ (ε₂ l).ofConv)
    (τ : CompactType A₁) (σ : CompactType A₂) :
    ∃ θ : CompactType (A₁ ⊗[ℝ] A₂), IsRationalProductCompactType τ σ θ :=
  exists_productCompactType_rational_tensor_isomorphism ε₁ ε₂ hε₁ hε₂ τ σ

end ProductTypes

section PrescribedProduct

variable {A₁ A₂ g h : Type u}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {Q₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g} [Q₁.Presentation] {Q₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) h} [Q₂.Presentation]

variable {G H : Type u} [Group G] [Group H]

/-- In a prescribed Levi tensor decomposition, fix the residual Hermitian
form and one occurring spectator type. One spectator vector compares the
Levi form with the residual form on every compact type at the same scale. -/
theorem reductiveProduct_spectator_slice_of_scalar
    (γ₁ : PairConjugation Q₁) (γ₂ : PairConjugation Q₂)
    (γ : PairConjugation (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
      (g := g × h) (productPairCoordinates Q₁ Q₂))
    (hγ : ProductConjugationCompatibility γ₁ γ₂ γ)
    (X : Representations.{u} (productPairCoordinates Q₁ Q₂))
    (HX : X.InvariantHermitianForm γ) (hHX : HX.toForm ≠ 0)
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (hε₁ : SeparatingPointFamily fun k ↦ (ε₁ k).ofConv)
    (Y₁ : Representations.{u} Q₁) (Y₂ : Representations.{u} Q₂)
    (hscalar : ∀ H G : Y₁.InvariantHermitianForm γ₁,
      H.toForm ≠ 0 → G.toForm ≠ 0 → ∃ r : ℝ, r ≠ 0 ∧ G.toForm = (r : ℂ) • H.toForm)
    (F : letI := productRationalTensor Y₁.coaction Y₂.coaction; letI := X.coaction
      Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (Y₁.V ⊗[ℂ] Y₂.V) X.V)
    (hF : Function.Bijective F)
    (hL : ∀ z t v w, F (Y₁.action z v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] Y₂.action t w) =
      X.action (z, t) (F (v ⊗ₜ[ℂ] w)))
    (H₀ : Y₁.InvariantHermitianForm γ₁) (hH₀ : H₀.toForm ≠ 0)
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε₂ : SeparatingPointFamily fun l ↦ (ε₂ l).ofConv)
    (σ : CompactType A₂)
    (hnoniso : ∀ H : Y₂.InvariantHermitianForm γ₂, H.toForm ≠ 0 →
      ∃ w ∈ σ.isotypic Y₂.coaction, H.toForm w w ≠ 0) :
    ∃ w ∈ σ.isotypic Y₂.coaction, ∃ c : ℝ, c ≠ 0 ∧
      (∀ x y, HX.toForm (F (x ⊗ₜ[ℂ] w)) (F (y ⊗ₜ[ℂ] w)) =
        (c : ℂ) * H₀.toForm x y) ∧
      ∀ (τ : CompactType A₁) (θ : CompactType (A₁ ⊗[ℝ] A₂)),
        IsRationalProductCompactType τ σ θ → ∀ x ∈ τ.isotypic Y₁.coaction,
          F (x ⊗ₜ[ℂ] w) ∈ θ.isotypic X.coaction := by
  obtain ⟨H₁, H₂, hH₁, hH₂, hform⟩ :=
    reductiveProduct_hermitian_forms_of_equiv_of_scalar γ₁ γ₂ γ hγ X HX hHX
      Y₁ Y₂ hscalar F hF hL
  obtain ⟨a, ha, hscale⟩ := hscalar H₀ H₁ hH₀ hH₁
  obtain ⟨w, hw, hww⟩ := hnoniso H₂ hH₂
  have him : (H₂.toForm w w).im = 0 := Complex.conj_eq_iff_im.mp (H₂.hermitian.eq w w)
  have hre : (H₂.toForm w w).re ≠ 0 := fun hz ↦ hww (Complex.ext hz him)
  have hrealValue : H₂.toForm w w = ((H₂.toForm w w).re : ℂ) :=
    Complex.ext rfl (by simpa only [Complex.ofReal_im] using him)
  refine ⟨w, hw, a * (H₂.toForm w w).re, mul_ne_zero ha hre, ?_, ?_⟩
  · intro x y
    rw [hform, hscale, hrealValue, Complex.ofReal_mul]
    simp only [LinearMap.smul_apply, smul_eq_mul, Complex.ofReal_re]
    ring
  · intro τ θ hθ x hx
    obtain ⟨E, hE⟩ := hθ
    have ht := tmul_mem_rational_isotypic_product ε₁ ε₂ hε₁ hε₂ τ σ θ E hE
      Y₁.coaction Y₂.coaction hx hw
    exact rationalCompactType_isotypic_map_le
      (productRationalTensor Y₁.coaction Y₂.coaction) X.coaction F θ ⟨_, ht, rfl⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H]

/-- In a prescribed Levi tensor decomposition, fix the residual Hermitian
form and one occurring spectator type. One spectator vector compares the
Levi form with the residual form on every compact type at the same scale. -/
theorem reductiveProduct_spectator_slice
    (γ₁ : PairConjugation Q₁) (γ₂ : PairConjugation Q₂)
    (γ : PairConjugation (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
      (g := g × h) (productPairCoordinates Q₁ Q₂))
    (hγ : ProductConjugationCompatibility γ₁ γ₂ γ)
    (X : Representations.{u} (productPairCoordinates Q₁ Q₂))
    (HX : X.InvariantHermitianForm γ) (hHX : HX.toForm ≠ 0)
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (hε₁ : SeparatingPointFamily fun k ↦ (ε₁ k).ofConv)
    (hc₁ : ∀ a, Continuous fun k ↦ (ε₁ k).ofConv a)
    (hreal : ∀ k, γ₁.coordinate.point (ε₁ k) = ε₁ k)
    (Y₁ : Representations.{u} Q₁) (Y₂ : Representations.{u} Q₂)
    (hI₁ : Y₁.IsIrreducible) (hadm₁ : HasFiniteMultiplicities Y₁.coaction)
    (F : letI := productRationalTensor Y₁.coaction Y₂.coaction; letI := X.coaction
      Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (Y₁.V ⊗[ℂ] Y₂.V) X.V)
    (hF : Function.Bijective F)
    (hL : ∀ z t v w, F (Y₁.action z v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] Y₂.action t w) =
      X.action (z, t) (F (v ⊗ₜ[ℂ] w)))
    (H₀ : Y₁.InvariantHermitianForm γ₁) (hH₀ : H₀.toForm ≠ 0)
    (hI₂ : Y₂.IsIrreducible)
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε₂ : SeparatingPointFamily fun l ↦ (ε₂ l).ofConv)
    (hc₂ : ∀ a, Continuous fun l ↦ (ε₂ l).ofConv a)
    (hreal₂ : ∀ l, γ₂.coordinate.point (ε₂ l) = ε₂ l)
    (σ : CompactType A₂) (hσ : σ.Occurs Y₂.coaction) :
    ∃ w ∈ σ.isotypic Y₂.coaction, ∃ c : ℝ, c ≠ 0 ∧
      (∀ x y, HX.toForm (F (x ⊗ₜ[ℂ] w)) (F (y ⊗ₜ[ℂ] w)) =
        (c : ℂ) * H₀.toForm x y) ∧
      ∀ (τ : CompactType A₁) (θ : CompactType (A₁ ⊗[ℝ] A₂)),
        IsRationalProductCompactType τ σ θ → ∀ x ∈ τ.isotypic Y₁.coaction,
          F (x ⊗ₜ[ℂ] w) ∈ θ.isotypic X.coaction :=
  reductiveProduct_spectator_slice_of_scalar γ₁ γ₂ γ hγ X HX hHX ε₁ hε₁ Y₁ Y₂
    (fun H G hH hG ↦ Representations.InvariantHermitianForm.pair_exists_nonzero_real_scalar
      ε₁ hε₁ hreal H G hc₁ hI₁ hadm₁ hH hG)
    F hF hL H₀ hH₀ ε₂ hε₂ σ
    (fun H hH ↦ Representations.InvariantHermitianForm.pair_occurring_type_has_nonisotropic_vector
      ε₂ hε₂ hreal₂ H hc₂ hI₂ hH σ hσ)

end PrescribedProduct

section ProductWitness

variable {A₁ A₂ g h G K Z : Type u}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  [Group G] [Group K]
  [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  [AddCommGroup Z] [Module ℂ Z]
  {P : GKCoordinates (ℂ ⊗[ℝ] A₁) g} [P.Presentation] {Q : GKCoordinates (ℂ ⊗[ℝ] A₂) h} [Q.Presentation]

/-- Opposite form signs in two full isotypic spaces of one factor give
opposite signs in the corresponding actual rational product types of the
same target representation. A single nonisotropic vector in the specified
spectator type suffices; its form value may have either sign. -/
theorem reductiveProduct_opposite_sign_witnesses
    (U : Representations.{u} P) (W : Representations.{u} Q)
    (γ₁ : PairConjugation P) (γ₂ : PairConjugation Q)
    (HU : U.InvariantHermitianForm γ₁) (HW : W.InvariantHermitianForm γ₂)
    (hW : W.IsIrreducible) (hHW : HW.toForm ≠ 0)
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : K →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε₁ : SeparatingPointFamily fun k ↦ (ε₁ k).ofConv)
    (hε₂ : SeparatingPointFamily fun l ↦ (ε₂ l).ofConv)
    (hc₂ : ∀ a, Continuous fun l ↦ (ε₂ l).ofConv a)
    (hreal₂ : ∀ l, γ₂.coordinate.point (ε₂ l) = ε₂ l)
    (c : RationalRepresentation (A₁ ⊗[ℝ] A₂) Z)
    (E : letI := productRationalTensor U.coaction W.coaction; letI := c
      Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (U.V ⊗[ℂ] W.V) Z)
    (B : Z →ₗ⋆[ℂ] Z →ₗ[ℂ] ℂ)
    (hform : ∀ u w, B (E (u ⊗ₜ[ℂ] w)) (E (u ⊗ₜ[ℂ] w)) =
      HU.toForm u u * HW.toForm w w)
    (τ₀ τ₁ : CompactType A₁) (σ : CompactType A₂) (hσ : σ.Occurs W.coaction)
    (u v : U.V) (hu : u ∈ τ₀.isotypic U.coaction) (hv : v ∈ τ₁.isotypic U.coaction)
    (hsign : (HU.toForm u u).re * (HU.toForm v v).re < 0) :
    ∃ θ₀ θ₁ : CompactType (A₁ ⊗[ℝ] A₂),
      IsRationalProductCompactType τ₀ σ θ₀ ∧ IsRationalProductCompactType τ₁ σ θ₁ ∧
      θ₀.Occurs c ∧ θ₁.Occurs c ∧
      ∃ w : W.V, w ∈ σ.isotypic W.coaction ∧ HW.toForm w w ≠ 0 ∧
        E (u ⊗ₜ[ℂ] w) ∈ θ₀.isotypic c ∧ E (v ⊗ₜ[ℂ] w) ∈ θ₁.isotypic c ∧
        (B (E (u ⊗ₜ[ℂ] w)) (E (u ⊗ₜ[ℂ] w))).re *
          (B (E (v ⊗ₜ[ℂ] w)) (E (v ⊗ₜ[ℂ] w))).re < 0 ∧
        IndefiniteOn B (θ₀.isotypic c ⊔ θ₁.isotypic c) := by
  obtain ⟨θ₀, hθ₀⟩ := exists_rationalProductCompactType ε₁ ε₂ hε₁ hε₂ τ₀ σ
  obtain ⟨θ₁, hθ₁⟩ := exists_rationalProductCompactType ε₁ ε₂ hε₁ hε₂ τ₁ σ
  obtain ⟨w, hw, hnw⟩ :=
    Representations.InvariantHermitianForm.pair_occurring_type_has_nonisotropic_vector
      ε₂ hε₂ hreal₂ HW hc₂ hW hHW σ hσ
  have hmem (τ : CompactType A₁) (θ : CompactType (A₁ ⊗[ℝ] A₂))
      (hθ : IsRationalProductCompactType τ σ θ)
      (x : U.V) (hx : x ∈ τ.isotypic U.coaction) : E (x ⊗ₜ[ℂ] w) ∈ θ.isotypic c := by
    obtain ⟨F, hF⟩ := hθ
    have ht := tmul_mem_rational_isotypic_product ε₁ ε₂ hε₁ hε₂ τ σ θ F hF
      U.coaction W.coaction hx hw
    exact rationalCompactType_isotypic_map_le
      (productRationalTensor U.coaction W.coaction) c E θ ⟨x ⊗ₜ[ℂ] w, ht, rfl⟩
  have huθ := hmem τ₀ θ₀ hθ₀ u hu
  have hvθ := hmem τ₁ θ₁ hθ₁ v hv
  have him : (HW.toForm w w).im = 0 := Complex.conj_eq_iff_im.mp (HW.hermitian.eq w w)
  have hre : (HW.toForm w w).re ≠ 0 := fun hz ↦ hnw (Complex.ext hz him)
  have hd (x : U.V) : (B (E (x ⊗ₜ[ℂ] w)) (E (x ⊗ₜ[ℂ] w))).re =
      (HU.toForm x x).re * (HW.toForm w w).re := by
    rw [hform, Complex.mul_re, him, mul_zero, sub_zero]
  have hproduct : (B (E (u ⊗ₜ[ℂ] w)) (E (u ⊗ₜ[ℂ] w))).re *
      (B (E (v ⊗ₜ[ℂ] w)) (E (v ⊗ₜ[ℂ] w))).re < 0 := by
    rw [hd u, hd v]
    have he : (HU.toForm u u).re * (HW.toForm w w).re *
        ((HU.toForm v v).re * (HW.toForm w w).re) =
          ((HU.toForm u u).re * (HU.toForm v v).re) * (HW.toForm w w).re ^ 2 := by ring
    rw [he]
    exact mul_neg_of_neg_of_pos hsign (sq_pos_of_ne_zero hre)
  have hu0 : E (u ⊗ₜ[ℂ] w) ≠ 0 := by
    intro hz
    simpa only [hz, map_zero, LinearMap.zero_apply, Complex.zero_re, zero_mul,
      lt_self_iff_false] using hproduct
  have hv0 : E (v ⊗ₜ[ℂ] w) ≠ 0 := by
    intro hz
    simpa only [hz, map_zero, LinearMap.zero_apply, Complex.zero_re, mul_zero,
      lt_self_iff_false] using hproduct
  refine ⟨θ₀, θ₁, hθ₀, hθ₁,
    rationalCompactType_occurs_of_isotypic_ne_zero c θ₀ huθ hu0,
    rationalCompactType_occurs_of_isotypic_ne_zero c θ₁ hvθ hv0,
    w, hw, hnw, huθ, hvθ, hproduct, ?_⟩
  have huS : E (u ⊗ₜ[ℂ] w) ∈ θ₀.isotypic c ⊔ θ₁.isotypic c :=
    (show θ₀.isotypic c ≤ θ₀.isotypic c ⊔ θ₁.isotypic c from le_sup_left) huθ
  have hvS : E (v ⊗ₜ[ℂ] w) ∈ θ₀.isotypic c ⊔ θ₁.isotypic c :=
    (show θ₁.isotypic c ≤ θ₀.isotypic c ⊔ θ₁.isotypic c from le_sup_right) hvθ
  rcases mul_neg_iff.mp hproduct with ⟨hp, hn⟩ | ⟨hn, hp⟩
  · exact ⟨E (u ⊗ₜ[ℂ] w), huS, E (v ⊗ₜ[ℂ] w), hvS, hp, hn⟩
  · exact ⟨E (v ⊗ₜ[ℂ] w), hvS, E (u ⊗ₜ[ℂ] w), huS, hp, hn⟩

end ProductWitness

end ClassicalFPP.SectionFour
