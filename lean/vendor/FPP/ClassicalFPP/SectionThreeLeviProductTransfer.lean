import ClassicalFPP.BottomLayerApplications
import ClassicalFPP.SectionFourPairConjugationTransport
import ClassicalFPP.CompactTypeTransport
import ClassicalFPP.SectionFourReductiveProductWitness

noncomputable section

open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option maxRecDepth 2048

namespace ClassicalFPP.SectionThree

open SectionFour

universe u

variable {A₁ A₂ B g₁ g₂ g : Type u}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [P₁.Presentation] {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation]

local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)
local notation "Pprod" => productPairCoordinates P₁ P₂

/-- The compact type of a product, viewed in the original Levi coordinates. -/
def productLeviCompactType (Φ : B ≃ₐc[ℂ] Bprod)
    (θ : CompactType (A₁ ⊗[ℝ] A₂)) : LeviCompactType B where
  dim := θ.dim
  action := corestrictRationalComodule Φ.symm.toBialgHom.toCoalgHom θ.action
  simple := by
    letI := θ.action
    letI := corestrictRationalComodule Φ.symm.toBialgHom.toCoalgHom θ.action
    let e := corestrictSubcomoduleOrderIso Φ.symm.toBialgHom.toCoalgHom Φ.symm.injective θ.action
    refine ⟨θ.simple.1, fun S ↦ ?_⟩
    rcases θ.simple.2 (e.symm S) with h | h
    · exact Or.inl ((e.apply_symm_apply S).symm.trans ((congrArg e h).trans e.map_bot))
    · exact Or.inr ((e.apply_symm_apply S).symm.trans ((congrArg e h).trans e.map_top))

theorem productLeviCompactType_isotypic (Φ : B ≃ₐc[ℂ] Bprod)
    (θ : CompactType (A₁ ⊗[ℝ] A₂)) (Z : Representations.{u} P) :
    (productLeviCompactType Φ θ).isotypic Z.coaction =
      θ.isotypic (corestrictRationalComodule («C» := B) («D» := Bprod)
        Φ.toBialgHom.toCoalgHom Z.coaction) := by
  let d : RationalRepresentation (A₁ ⊗[ℝ] A₂) Z.V :=
    corestrictRationalComodule («C» := B) («D» := Bprod) Φ.toBialgHom.toCoalgHom Z.coaction
  have hd := corestrictRationalComodule_equiv_cancel (C := Bprod) Φ Z.coaction
  letI : TauCeti.Comodule ℂ Bprod (Fin θ.dim → ℂ) := θ.action
  letI : TauCeti.Comodule ℂ Bprod Z.V := d
  letI : TauCeti.Comodule ℂ B (Fin θ.dim → ℂ) :=
    corestrictRationalComodule («C» := Bprod) («D» := B) Φ.symm.toBialgHom.toCoalgHom θ.action
  letI : TauCeti.Comodule ℂ B Z.V :=
    corestrictRationalComodule («C» := Bprod) («D» := B) Φ.symm.toBialgHom.toCoalgHom d
  let e := corestrictHomEquiv_of_injective Φ.symm.toBialgHom.toCoalgHom Φ.symm.injective θ.action d
  have he : (productLeviCompactType Φ θ).isotypic
        (corestrictRationalComodule Φ.symm.toBialgHom.toCoalgHom d) = θ.isotypic d := by
    change (⨆ f : Hom ℂ B (Fin θ.dim → ℂ) Z.V, LinearMap.range f.toLinearMap) =
      ⨆ f : Hom ℂ Bprod (Fin θ.dim → ℂ) Z.V, LinearMap.range f.toLinearMap
    exact le_antisymm
      (iSup_le fun f ↦ le_iSup_of_le (e.symm f) le_rfl)
      (iSup_le fun f ↦ le_iSup_of_le (e f) le_rfl)
  exact (congrArg (productLeviCompactType Φ θ).isotypic hd).symm.trans he

/-- A surjection from one compact type to another lets every copy of the
target type be read as an image of the source type. -/
theorem leviCompactType_isotypic_le_of_type_surjection
    (S T : LeviCompactType B) (Z : Representations.{u} P)
    (f : letI := S.action; letI := T.action; Hom ℂ B (Fin S.dim → ℂ) (Fin T.dim → ℂ))
    (hf : Function.Surjective f) :
    T.isotypic Z.coaction ≤ S.isotypic Z.coaction := by
  letI := S.action
  letI := T.action
  letI := Z.coaction
  change (⨆ j : Hom ℂ B (Fin T.dim → ℂ) Z.V, LinearMap.range j.toLinearMap) ≤
    ⨆ j : Hom ℂ B (Fin S.dim → ℂ) Z.V, LinearMap.range j.toLinearMap
  refine iSup_le fun j ↦ le_iSup_of_le (j.comp f) ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := hf x
  exact ⟨y, rfl⟩

variable {K₁ K₂ : Type u} [Group K₁] [Group K₂]

/-- A prescribed exterior tensor product presentation of a Levi module.
The pair coordinates and the tensor isomorphism retain the compact and
Lie actions and identify their real conjugations. -/
structure LeviProductPresentation
    (Γ : PairConjugation P) (γ₁ : PairConjugation P₁) (γ₂ : PairConjugation P₂)
    (Z : Representations.{u} P) (J : Representations.{u} P₁) (W : Representations.{u} P₂) where
  coordinates : B ≃ₐc[ℂ] Bprod
  lie : (g₁ × g₂) ≃ₗ⁅ℂ⁆ g
  conjugation : PairConjugation (B := Bprod) (g := g₁ × g₂) Pprod
  lie_conjugation : ∀ z, lie (conjugation.lie z) = Γ.lie (lie z)
  compact_conjugation : ∀ z, coordinates (Γ.coordinate.equiv z) =
    conjugation.coordinate.equiv (coordinates z)
  product_conjugation : ProductConjugationCompatibility γ₁ γ₂ conjugation
  productModule : Representations.{u} Pprod
  intoOriginal : letI := productModule.coaction
    letI := corestrictRationalComodule («C» := B) («D» := Bprod)
      coordinates.toBialgHom.toCoalgHom Z.coaction
    Hom ℂ Bprod productModule.V Z.V
  into_bijective : Function.Bijective intoOriginal
  into_lie : ∀ z x, intoOriginal (productModule.action z x) =
    Z.action (lie z) (intoOriginal x)
  into_compact : ∀ (p : Bprod →ₐ[ℂ] ℂ) x,
    intoOriginal (@atPoint Bprod _ _ _ _ _ p productModule.coaction x) =
      @atPoint B Z.V _ _ _ _ (p.comp coordinates.toBialgHom.toAlgHom) Z.coaction (intoOriginal x)
  into_tensor : letI := productRationalTensor J.coaction W.coaction
    letI := productModule.coaction
    Hom ℂ Bprod (J.V ⊗[ℂ] W.V) productModule.V
  tensor_bijective : Function.Bijective into_tensor
  tensor_lie : ∀ z t x w,
    into_tensor (J.action z x ⊗ₜ[ℂ] w + x ⊗ₜ[ℂ] W.action t w) =
      productModule.action (z, t) (into_tensor (x ⊗ₜ[ℂ] w))

/-- The prescribed tensor isomorphism with values in the original Levi. -/
def LeviProductPresentation.tensorMap
    {Γ : PairConjugation P} {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}
    {Z : Representations.{u} P} {J : Representations.{u} P₁} {W : Representations.{u} P₂}
    (L : LeviProductPresentation Γ γ₁ γ₂ Z J W) : (J.V ⊗[ℂ] W.V) →ₗ[ℂ] Z.V := by
  letI := productRationalTensor J.coaction W.coaction
  letI := L.productModule.coaction
  letI := corestrictRationalComodule («C» := B) («D» := Bprod)
    L.coordinates.toBialgHom.toCoalgHom Z.coaction
  exact L.intoOriginal.toLinearMap.comp L.into_tensor.toLinearMap

/-- The form comparison used in Theorem 3.12, on the original Levi
module. The isomorphism with the prescribed external product is used
simultaneously for the form and for every compact type. -/
theorem LeviProductPresentation.spectator_slice_of_scalar
    {Γ : PairConjugation P} {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}
    {Z : Representations.{u} P} {J : Representations.{u} P₁} {W : Representations.{u} P₂}
    (L : LeviProductPresentation Γ γ₁ γ₂ Z J W) (b : Z.InvariantHermitianForm Γ) (hb : b.toForm ≠ 0)
    (hscalar : ∀ H G : J.InvariantHermitianForm γ₁,
      H.toForm ≠ 0 → G.toForm ≠ 0 → ∃ r : ℝ, r ≠ 0 ∧ G.toForm = (r : ℂ) • H.toForm)
    (ε₁ : K₁ →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (hε₁ : SeparatingPointFamily fun k ↦ (ε₁ k).ofConv)
    (ε₂ : K₂ →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε₂ : SeparatingPointFamily fun k ↦ (ε₂ k).ofConv)
    (h₀ : J.InvariantHermitianForm γ₁) (hh₀ : h₀.toForm ≠ 0)
    (σ : CompactType A₂)
    (hnoniso : ∀ H : W.InvariantHermitianForm γ₂, H.toForm ≠ 0 →
      ∃ w ∈ σ.isotypic W.coaction, H.toForm w w ≠ 0) :
    ∃ w ∈ σ.isotypic W.coaction, ∃ c : ℝ, c ≠ 0 ∧
      (∀ x y, b.toForm (L.tensorMap (x ⊗ₜ[ℂ] w)) (L.tensorMap (y ⊗ₜ[ℂ] w)) = (c : ℂ) * h₀.toForm x y) ∧
      ∀ (τ : CompactType A₁) (θ : CompactType (A₁ ⊗[ℝ] A₂)),
        IsRationalProductCompactType τ σ θ → ∀ x ∈ τ.isotypic J.coaction,
          L.tensorMap (x ⊗ₜ[ℂ] w) ∈ (productLeviCompactType L.coordinates θ).isotypic Z.coaction := by
  let d : RationalRepresentation (A₁ ⊗[ℝ] A₂) Z.V :=
    corestrictRationalComodule («C» := B) («D» := Bprod) L.coordinates.toBialgHom.toCoalgHom Z.coaction
  letI := productRationalTensor J.coaction W.coaction
  letI := L.productModule.coaction
  letI := d
  let bprod : L.productModule.InvariantHermitianForm L.conjugation :=
    { toForm := (b.toForm.compl₂ L.intoOriginal.toLinearMap).comp L.intoOriginal.toLinearMap
      hermitian := ⟨fun x y ↦ b.hermitian.eq (L.intoOriginal x) (L.intoOriginal y)⟩
      lieInvariant := by
        intro z x y
        change b.toForm (L.intoOriginal (L.productModule.action z x)) (L.intoOriginal y) =
          b.toForm (L.intoOriginal x) (L.intoOriginal (-L.productModule.action (L.conjugation.lie z) y))
        rw [map_neg, L.into_lie, L.into_lie, L.lie_conjugation]
        exact b.lieInvariant _ _ _
      compactInvariant := by
        intro p x y
        change b.toForm
          (L.intoOriginal.toLinearMap (@atPoint Bprod _ _ _ _ _ (L.conjugation.coordinate.point p).ofConv
            L.productModule.coaction x))
          (L.intoOriginal.toLinearMap (@atPoint Bprod _ _ _ _ _ p.ofConv L.productModule.coaction y)) = _
        simp only [Hom.coe_toLinearMap, L.into_compact]
        have he := b.compactInvariant
          (toConv (p.ofConv.comp L.coordinates.toBialgHom.toAlgHom))
          (L.intoOriginal x) (L.intoOriginal y)
        rw [coordinatePoint_pull_conjugation (C := B) (D := Bprod)
          L.coordinates.toBialgHom Γ.coordinate
          L.conjugation.coordinate L.compact_conjugation] at he
        exact he }
  have hbprod : bprod.toForm ≠ 0 := by
    intro hz
    apply hb
    ext x y
    obtain ⟨x, rfl⟩ := L.into_bijective.2 x
    obtain ⟨y, rfl⟩ := L.into_bijective.2 y
    simpa only [bprod, LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.zero_apply,
      Hom.coe_toLinearMap] using
      congrArg (fun F : L.productModule.V →ₗ⋆[ℂ] L.productModule.V →ₗ[ℂ] ℂ ↦ F x y) hz
  obtain ⟨w, hw, c, hc, hf, ht⟩ :=
    reductiveProduct_spectator_slice_of_scalar (A₁ := A₁) (A₂ := A₂)
      γ₁ γ₂ L.conjugation L.product_conjugation L.productModule bprod hbprod
      ε₁ hε₁ J W hscalar L.into_tensor L.tensor_bijective L.tensor_lie
      h₀ hh₀ ε₂ hε₂ σ hnoniso
  refine ⟨w, hw, c, hc, ?_, ?_⟩
  · intro x y
    simpa only [bprod, LeviProductPresentation.tensorMap, LinearMap.comp_apply,
      LinearMap.compl₂_apply, Hom.coe_toLinearMap] using hf x y
  · intro τ θ hθ x hx
    rw [productLeviCompactType_isotypic]
    exact rationalCompactType_isotypic_map_le (A := A₁ ⊗[ℝ] A₂)
      L.productModule.coaction d L.intoOriginal θ
      ⟨_, ht τ θ hθ x hx, by
        simp only [LeviProductPresentation.tensorMap, LinearMap.comp_apply, Hom.coe_toLinearMap]⟩

variable [TopologicalSpace K₁] [IsTopologicalGroup K₁] [T2Space K₁] [CompactSpace K₁]
  [MeasurableSpace K₁] [BorelSpace K₁]
  [TopologicalSpace K₂] [IsTopologicalGroup K₂] [T2Space K₂] [CompactSpace K₂]
  [MeasurableSpace K₂] [BorelSpace K₂]

/-- The form comparison used in Theorem 3.12, on the original Levi
module. The isomorphism with the prescribed external product is used
simultaneously for the form and for every compact type. -/
theorem LeviProductPresentation.spectator_slice
    {Γ : PairConjugation P} {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}
    {Z : Representations.{u} P} {J : Representations.{u} P₁} {W : Representations.{u} P₂}
    (L : LeviProductPresentation Γ γ₁ γ₂ Z J W) (b : Z.InvariantHermitianForm Γ) (hb : b.toForm ≠ 0)
    (hJ : J.IsIrreducible) (hadm : HasFiniteMultiplicities J.coaction) (hW : W.IsIrreducible)
    (ε₁ : K₁ →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (hε₁ : SeparatingPointFamily fun k ↦ (ε₁ k).ofConv)
    (hc₁ : ∀ a, Continuous fun k ↦ (ε₁ k).ofConv a)
    (hr₁ : ∀ k, γ₁.coordinate.point (ε₁ k) = ε₁ k)
    (ε₂ : K₂ →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε₂ : SeparatingPointFamily fun k ↦ (ε₂ k).ofConv)
    (hc₂ : ∀ a, Continuous fun k ↦ (ε₂ k).ofConv a)
    (hr₂ : ∀ k, γ₂.coordinate.point (ε₂ k) = ε₂ k)
    (h₀ : J.InvariantHermitianForm γ₁) (hh₀ : h₀.toForm ≠ 0)
    (σ : CompactType A₂) (hσ : σ.Occurs W.coaction) :
    ∃ w ∈ σ.isotypic W.coaction, ∃ c : ℝ, c ≠ 0 ∧
      (∀ x y, b.toForm (L.tensorMap (x ⊗ₜ[ℂ] w)) (L.tensorMap (y ⊗ₜ[ℂ] w)) = (c : ℂ) * h₀.toForm x y) ∧
      ∀ (τ : CompactType A₁) (θ : CompactType (A₁ ⊗[ℝ] A₂)),
        IsRationalProductCompactType τ σ θ → ∀ x ∈ τ.isotypic J.coaction,
          L.tensorMap (x ⊗ₜ[ℂ] w) ∈ (productLeviCompactType L.coordinates θ).isotypic Z.coaction :=
  L.spectator_slice_of_scalar b hb
    (fun H G hH hG ↦ Representations.InvariantHermitianForm.pair_exists_nonzero_real_scalar
      ε₁ hε₁ hr₁ H G hc₁ hJ hadm hH hG)
    ε₁ hε₁ ε₂ hε₂ h₀ hh₀ σ
    (fun H hH ↦ Representations.InvariantHermitianForm.pair_occurring_type_has_nonisotropic_vector
      ε₂ hε₂ hr₂ H hc₂ hW hH σ hσ)

end ClassicalFPP.SectionThree
