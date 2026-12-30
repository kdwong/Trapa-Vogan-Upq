import ClassicalFPP.SectionFourReductiveTensorDecomposition
import ClassicalFPP.SectionFourReductiveHermitianFactors

/-! Rational and Hermitian tensor decompositions for arbitrary real
algebraic pairs, including reductive pairs with nonzero centers. -/

noncomputable section
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

universe u

variable {A₁ A₂ g h : Type u}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {Q₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g} [Q₁.Presentation] {Q₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) h} [Q₂.Presentation]

/-- The product real conjugation is componentwise on both the algebraic
point group and the complex Lie algebra. -/
structure ProductConjugationCompatibility
    (γ₁ : PairConjugation Q₁) (γ₂ : PairConjugation Q₂)
    (γ : PairConjugation (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
      (g := g × h) (productPairCoordinates Q₁ Q₂)) : Prop where
  point : ∀ p q, γ.coordinate.point ((productPointEquiv A₁ A₂).symm (p, q)) =
    (productPointEquiv A₁ A₂).symm (γ₁.coordinate.point p, γ₂.coordinate.point q)
  lie : ∀ z t, γ.lie (z, t) = (γ₁.lie z, γ₂.lie t)

private theorem tensor_atPoint_pair
    {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (d₁ : RationalRepresentation A₁ U) (d₂ : RationalRepresentation A₂ V)
    (p : WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (q : WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ)) (v : U) (w : V) :
    atPoint ((productPointEquiv A₁ A₂).symm (p, q)).ofConv
      (productRationalTensor d₁ d₂) (v ⊗ₜ[ℂ] w) =
        atPoint p.ofConv d₁ v ⊗ₜ[ℂ] atPoint q.ofConv d₂ w := by
  have hp := congrArg (fun pq ↦ pq.1.ofConv)
    ((productPointEquiv A₁ A₂).apply_symm_apply (p, q))
  have hq := congrArg (fun pq ↦ pq.2.ofConv)
    ((productPointEquiv A₁ A₂).apply_symm_apply (p, q))
  rw [productPointEquiv_fst] at hp
  rw [productPointEquiv_snd] at hq
  rw [productRationalTensor_atPoint, hp, hq]

private theorem point_one
    {A U : Type*} [CommRing A] [HopfAlgebra ℂ A]
    [AddCommGroup U] [Module ℂ U] (d : TauCeti.Comodule ℂ A U) (v : U) :
    atPoint (1 : WithConv (A →ₐ[ℂ] ℂ)).ofConv d v = v := by
  change pointRepresentation d 1 v = v
  rw [(pointRepresentation d).map_one]
  rfl

/-- Factor the Levi form in a prescribed external tensor decomposition.
The two factors and the intertwining isomorphism are fixed in advance. -/
theorem reductiveProduct_hermitian_forms_of_equiv_of_scalar
    (γ₁ : PairConjugation Q₁) (γ₂ : PairConjugation Q₂)
    (γ : PairConjugation (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
      (g := g × h) (productPairCoordinates Q₁ Q₂))
    (hγ : ProductConjugationCompatibility γ₁ γ₂ γ)
    (X : Representations.{u} (productPairCoordinates Q₁ Q₂))
    (HX : X.InvariantHermitianForm γ) (hHX : HX.toForm ≠ 0)
    (Y₁ : Representations.{u} Q₁) (Y₂ : Representations.{u} Q₂)
    (hscalar : ∀ H G : Y₁.InvariantHermitianForm γ₁,
      H.toForm ≠ 0 → G.toForm ≠ 0 → ∃ r : ℝ, r ≠ 0 ∧ G.toForm = (r : ℂ) • H.toForm)
    (F : letI := productRationalTensor Y₁.coaction Y₂.coaction; letI := X.coaction
      Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (Y₁.V ⊗[ℂ] Y₂.V) X.V)
    (hF : Function.Bijective F)
    (hL : ∀ z t v w, F (Y₁.action z v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] Y₂.action t w) =
      X.action (z, t) (F (v ⊗ₜ[ℂ] w))) :
    ∃ (H₁ : Y₁.InvariantHermitianForm γ₁) (H₂ : Y₂.InvariantHermitianForm γ₂),
      H₁.toForm ≠ 0 ∧ H₂.toForm ≠ 0 ∧
      ∀ v v' w w', HX.toForm (F (v ⊗ₜ[ℂ] w)) (F (v' ⊗ₜ[ℂ] w')) =
        H₁.toForm v v' * H₂.toForm w w' := by
  let d := productRationalTensor Y₁.coaction Y₂.coaction
  letI := d
  letI := X.coaction
  let B : (Y₁.V ⊗[ℂ] Y₂.V) →ₗ⋆[ℂ] (Y₁.V ⊗[ℂ] Y₂.V) →ₗ[ℂ] ℂ :=
    (HX.toForm.compl₂ F.toLinearMap).comp F.toLinearMap
  have hsym : B.IsSymm := ⟨fun s t ↦ HX.hermitian.eq (F s) (F t)⟩
  have hne : B ≠ 0 := by
    intro hz
    apply hHX
    ext x y
    obtain ⟨s, rfl⟩ := hF.2 x
    obtain ⟨t, rfl⟩ := hF.2 y
    exact congrArg (fun b : (Y₁.V ⊗[ℂ] Y₂.V) →ₗ⋆[ℂ] (Y₁.V ⊗[ℂ] Y₂.V) →ₗ[ℂ] ℂ ↦ b s t) hz
  have hFK (p : WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
      (q : WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ)) (v : Y₁.V) (w : Y₂.V) :
      F (atPoint p.ofConv Y₁.coaction v ⊗ₜ[ℂ] atPoint q.ofConv Y₂.coaction w) =
        atPoint ((productPointEquiv A₁ A₂).symm (p, q)).ofConv X.coaction (F (v ⊗ₜ[ℂ] w)) := by
    have hn := (atPoint_natural (c := d) (d := X.coaction)
      ((productPointEquiv A₁ A₂).symm (p, q)).ofConv
      F.toLinearMap F.map_coact (v ⊗ₜ[ℂ] w)).symm
    exact (congrArg (fun s : Y₁.V ⊗[ℂ] Y₂.V ↦ F s)
      (tensor_atPoint_pair Y₁.coaction Y₂.coaction p q v w)).symm.trans hn
  have hKB (p : WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
      (q : WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ)) (v v' : Y₁.V) (w w' : Y₂.V) :
      B (atPoint (γ₁.coordinate.point p).ofConv Y₁.coaction v ⊗ₜ[ℂ]
          atPoint (γ₂.coordinate.point q).ofConv Y₂.coaction w)
        (atPoint p.ofConv Y₁.coaction v' ⊗ₜ[ℂ] atPoint q.ofConv Y₂.coaction w') =
          B (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') := by
    change HX.toForm (F _) (F _) = HX.toForm (F _) (F _)
    rw [hFK, hFK, ← hγ.point]
    exact HX.compactInvariant _ _ _
  have hL₁ (z : g) (v : Y₁.V) (w : Y₂.V) :
      F (Y₁.action z v ⊗ₜ[ℂ] w) = X.action (z, 0) (F (v ⊗ₜ[ℂ] w)) := by
    simpa only [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero] using hL z 0 v w
  have hL₂ (t : h) (v : Y₁.V) (w : Y₂.V) :
      F (v ⊗ₜ[ℂ] Y₂.action t w) = X.action (0, t) (F (v ⊗ₜ[ℂ] w)) := by
    simpa only [map_zero, LinearMap.zero_apply, TensorProduct.zero_tmul, zero_add] using hL 0 t v w
  obtain ⟨H₁, H₂, hH₁, hH₂, hform⟩ :=
    Representations.pair_factor_invariantHermitianForm_of_scalar Y₁ Y₂ γ₁ γ₂ hscalar B hsym hne
      (by
        intro p v v' w w'
        simpa only [CoordinateConjugation.point_one, point_one] using hKB p 1 v v' w w')
      (by
        intro z v v' w w'
        change HX.toForm (F _) (F _) = HX.toForm (F _) (F _)
        rw [hL₁, TensorProduct.neg_tmul, map_neg, hL₁]
        simpa only [hγ.lie, map_zero] using HX.lieInvariant (z, 0) (F (v ⊗ₜ[ℂ] w)) (F (v' ⊗ₜ[ℂ] w')))
      (by
        intro q v v' w w'
        simpa only [CoordinateConjugation.point_one, point_one] using hKB 1 q v v' w w')
      (by
        intro t v v' w w'
        change HX.toForm (F _) (F _) = HX.toForm (F _) (F _)
        rw [hL₂, TensorProduct.tmul_neg, map_neg, hL₂]
        simpa only [hγ.lie, map_zero] using HX.lieInvariant (0, t) (F (v ⊗ₜ[ℂ] w)) (F (v' ⊗ₜ[ℂ] w')))
  exact ⟨H₁, H₂, hH₁, hH₂, hform⟩

variable {G H : Type u} [Group G] [Group H]
  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H] [BorelSpace (G × H)]

/-- Factor the Levi form in a prescribed external tensor decomposition.
The two factors and the intertwining isomorphism are fixed in advance. -/
theorem reductiveProduct_hermitian_forms_of_equiv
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
      X.action (z, t) (F (v ⊗ₜ[ℂ] w))) :
    ∃ (H₁ : Y₁.InvariantHermitianForm γ₁) (H₂ : Y₂.InvariantHermitianForm γ₂),
      H₁.toForm ≠ 0 ∧ H₂.toForm ≠ 0 ∧
      ∀ v v' w w', HX.toForm (F (v ⊗ₜ[ℂ] w)) (F (v' ⊗ₜ[ℂ] w')) =
        H₁.toForm v v' * H₂.toForm w w' :=
  reductiveProduct_hermitian_forms_of_equiv_of_scalar γ₁ γ₂ γ hγ X HX hHX Y₁ Y₂
    (fun H G hH hG ↦ Representations.InvariantHermitianForm.pair_exists_nonzero_real_scalar
      ε₁ hε₁ hreal H G hc₁ hI₁ hadm₁ hH hG) F hF hL

/-- One actual rational tensor isomorphism realizes the irreducible
admissible product decomposition and factors its invariant Hermitian form.
No semisimplicity of either Lie algebra is assumed. -/
theorem reductiveProduct_hermitian_tensor_decomposition
    (γ₁ : PairConjugation Q₁) (γ₂ : PairConjugation Q₂)
    (γ : PairConjugation (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
      (g := g × h) (productPairCoordinates Q₁ Q₂))
    (hγ : ProductConjugationCompatibility γ₁ γ₂ γ)
    (X : Representations.{u} (productPairCoordinates Q₁ Q₂))
    (hX : X.IsIrreducible) (hadm : HasFiniteMultiplicities X.coaction)
    (HX : X.InvariantHermitianForm γ) (hHX : HX.toForm ≠ 0)
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε₁ : SeparatingPointFamily fun k ↦ (ε₁ k).ofConv)
    (hε₂ : SeparatingPointFamily fun l ↦ (ε₂ l).ofConv)
    (hc₁ : ∀ a, Continuous fun k ↦ (ε₁ k).ofConv a)
    (hc₂ : ∀ a, Continuous fun l ↦ (ε₂ l).ofConv a)
    (hreal : ∀ k, γ₁.coordinate.point (ε₁ k) = ε₁ k) :
    ∃ (Y₁ : Representations.{u} Q₁) (Y₂ : Representations.{u} Q₂),
      Y₁.IsHarishChandra ∧ Y₁.IsIrreducible ∧ Y₂.IsHarishChandra ∧ Y₂.IsIrreducible ∧
      ∃ (H₁ : Y₁.InvariantHermitianForm γ₁) (H₂ : Y₂.InvariantHermitianForm γ₂),
        H₁.toForm ≠ 0 ∧ H₂.toForm ≠ 0 ∧
        letI := productRationalTensor Y₁.coaction Y₂.coaction
        letI := X.coaction
        ∃ F : Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (Y₁.V ⊗[ℂ] Y₂.V) X.V,
          Function.Bijective F ∧
          (∀ z t v w, F (Y₁.action z v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] Y₂.action t w) =
            X.action (z, t) (F (v ⊗ₜ[ℂ] w))) ∧
          ∀ v v' w w', HX.toForm (F (v ⊗ₜ[ℂ] w)) (F (v' ⊗ₜ[ℂ] w')) =
            H₁.toForm v v' * H₂.toForm w w' := by
  obtain ⟨Y₁, Y₂, hHC₁, hI₁, hHC₂, hI₂, F, hF, hL⟩ :=
    reductiveProduct_rational_tensor_decomposition Q₁ Q₂ X hX hadm
      ε₁ ε₂ hε₁ hε₂ hc₁ hc₂
  obtain ⟨H₁, H₂, hH₁, hH₂, hform⟩ :=
    reductiveProduct_hermitian_forms_of_equiv γ₁ γ₂ γ hγ X HX hHX
      ε₁ hε₁ hc₁ hreal Y₁ Y₂ hI₁ (Y₁.admissible hHC₁) F hF hL
  exact ⟨Y₁, Y₂, hHC₁, hI₁, hHC₂, hI₂, H₁, H₂, hH₁, hH₂, F, hF, hL, hform⟩

end ClassicalFPP.SectionFour
