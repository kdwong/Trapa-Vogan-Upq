import ClassicalFPP.TensorHermitianFactorization
import ClassicalFPP.HarishChandraForms
import ClassicalFPP.GoodRangeUnitaryReflection

/-! Invariant Hermitian forms for irreducible admissible modules of an
algebraic pair. No semisimplicity of the Lie algebra is required. -/

noncomputable section
open WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option maxHeartbeats 900000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations.InvariantHermitianForm

universe u

variable {A₀ g K : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g] [LieAlgebra ℂ g] [Group K]
  {P : GKCoordinates (ℂ ⊗[ℝ] A₀) g} [P.Presentation] {X : Representations.{u} P}
  {γ : PairConjugation P}
  (ε : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
  (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)

include hε in
/-- The left radical of a nonzero invariant sesquilinear form vanishes
on an irreducible module of an algebraic pair. -/
theorem pair_invariant_separatingLeft
    (b : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ)
    (hK : ∀ k v w, b (atPoint (ε k).ofConv X.coaction v)
      (atPoint (ε k).ofConv X.coaction w) = b v w)
    (hLie : ∀ z v w, b (X.action z v) w = b v (-X.action (γ.lie z) w))
    (hX : X.IsIrreducible) (hne : b ≠ 0) : b.SeparatingLeft := by
  letI := X.coaction
  let R := LinearMap.ker b
  let ρ := (pointRepresentation X.coaction).comp ε
  have hR (k : K) (v : X.V) (hv : v ∈ R) : atPoint (ε k).ofConv X.coaction v ∈ R := by
    apply LinearMap.ext
    intro w
    have h := hK k v (ρ k⁻¹ w)
    change b (ρ k v) (ρ k (ρ k⁻¹ w)) = b v (ρ k⁻¹ w) at h
    rw [Representation.self_inv_apply] at h
    exact h.trans (DFunLike.congr_fun hv _)
  let S := subcomoduleOfSeparatingPoints (fun k ↦ (ε k).ofConv) hε X.coaction R hR
  have hstable (z : g) (v : X.V) (hv : v ∈ S) : X.action z v ∈ S := by
    change v ∈ R at hv
    change X.action z v ∈ R
    apply LinearMap.ext
    intro w
    exact (hLie z v w).trans (DFunLike.congr_fun hv _)
  rcases hX.2 S hstable with hs | hs
  · intro v hv
    have hvS : v ∈ S := LinearMap.ext hv
    simpa only [hs, TauCeti.Subcomodule.mem_bot] using hvS
  · apply False.elim
    apply hne
    apply LinearMap.ext
    intro v
    have hv : v ∈ S := hs ▸ TauCeti.Subcomodule.mem_top v
    exact hv

variable (hreal : ∀ k, γ.coordinate.point (ε k) = ε k)

include hreal in
private theorem compact_fixed_invariance (H : X.InvariantHermitianForm γ)
    (k : K) (v w : X.V) :
    H.toForm (atPoint (ε k).ofConv X.coaction v)
      (atPoint (ε k).ofConv X.coaction w) = H.toForm v w := by
  simpa only [hreal] using H.compactInvariant (ε k) v w

include hε hreal in
/-- Every nonzero invariant Hermitian form on an irreducible joint module
is nondegenerate, including when its Lie algebra has a center. -/
theorem pair_nondegenerate_of_irreducible (H : X.InvariantHermitianForm γ)
    (hX : X.IsIrreducible) (hne : H.toForm ≠ 0) : H.toForm.Nondegenerate := by
  have hl := pair_invariant_separatingLeft ε hε H.toForm
    (compact_fixed_invariance ε hreal H) H.lieInvariant hX hne
  exact ⟨hl, fun v hv ↦ hl v fun w ↦ H.hermitian.eq_iff.mpr (hv w)⟩

include hε hreal in
/-- An occurring finite-dimensional compact type with a positive reference
form determines the scalar between two invariant forms on an irreducible
admissible algebraic joint module. -/
theorem pair_forms_scalar_of_positive_compact_type
    (H G : X.InvariantHermitianForm γ)
    (hX : X.IsIrreducible) (hadm : HasFiniteMultiplicities X.coaction)
    (hH : H.toForm ≠ 0) (hG : G.toForm ≠ 0)
    (hss : Representation.IsSemisimpleRepresentation ((pointRepresentation X.coaction).comp ε))
    (τ : CompactType A₀) (hτ : τ.Occurs X.coaction)
    (p : (Fin τ.dim → ℂ) →ₗ⋆[ℂ] (Fin τ.dim → ℂ) →ₗ[ℂ] ℂ)
    (hp : p.IsSymm)
    (hpinv : ∀ k v w, p (atPoint (ε k).ofConv τ.action v)
      (atPoint (ε k).ofConv τ.action w) = p v w)
    (hpos : ∀ v, v ≠ 0 → 0 < (p v v).re) :
    ∃ r : ℝ, r ≠ 0 ∧ G.toForm = (r : ℂ) • H.toForm := by
  let S := τ.isotypic X.coaction
  have hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀) :=
    fun a b h ↦ hε a b fun k ↦ h (ε k).ofConv
  letI : Module.Finite ℂ S := τ.isotypic_finite X.coaction hB hadm
  letI : Nontrivial S := τ.isotypic_nontrivial_of_occurs X.coaction hτ
  let δ := (pointRepresentation τ.action).comp ε
  let ξ := (pointRepresentation X.coaction).comp ε
  letI : Representation.IsIrreducible δ := restriction_irreducible ε hε τ.action τ.simple
  letI : Representation.IsSemisimpleRepresentation ξ := hss
  have he : ClassicalFPP.isotypic δ ξ = S :=
    (restriction_isotypic ε hε τ.action X.coaction).trans (τ.evaluation_range X.coaction)
  obtain ⟨C, hC⟩ := exists_isCompl (isotypicSubrepresentation δ ξ)
  have htop : ClassicalFPP.isotypic δ ξ ⊔ C.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hC.sup_eq_top
  have horth (J : X.InvariantHermitianForm γ) (c : C.toSubmodule) (x : S) :
      J.toForm x.val c.val = 0 :=
    J.hermitian.eq_iff.mpr (disjoint_isotypic_pairing_zero δ ξ p hp hpos hpinv J.toForm
      (compact_fixed_invariance ε hreal J) C hC.disjoint.symm c x.val (he.symm ▸ x.property))
  have hHnd := pair_nondegenerate_of_irreducible ε hε hreal H hX hH
  have hSnd : (H.toForm.domRestrict₁₂ S S).Nondegenerate :=
    by
      rw [← he]
      exact isotypic_nondegenerate_of_positive_reference δ ξ p hp hpos hpinv H.toForm
        hHnd H.hermitian (compact_fixed_invariance ε hreal H)
  obtain ⟨a, v, hv, hker⟩ := exists_sesquilinear_scalar_kernel
    (H.toForm.domRestrict₁₂ S S) (G.toForm.domRestrict₁₂ S S) hSnd
  let b := G.toForm - a • H.toForm
  have hrad (w : X.V) : b v.val w = 0 := by
    have hw : w ∈ ClassicalFPP.isotypic δ ξ ⊔ C.toSubmodule := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨i, hi, c, hc, rfl⟩ := Submodule.mem_sup.mp hw
    change G.toForm v.val (i + c) - a * H.toForm v.val (i + c) = 0
    rw [map_add, map_add, horth G ⟨c, hc⟩ v, horth H ⟨c, hc⟩ v, add_zero, add_zero]
    exact sub_eq_zero.mpr (hker ⟨i, he ▸ hi⟩)
  have hzero : b = 0 := by
    by_contra hb
    apply hv
    apply Subtype.ext
    apply pair_invariant_separatingLeft (γ := γ) ε hε b ?_ ?_ hX hb v.val hrad
    · intro k u w
      change G.toForm (atPoint (ε k).ofConv X.coaction u)
          (atPoint (ε k).ofConv X.coaction w) -
        a * H.toForm (atPoint (ε k).ofConv X.coaction u)
          (atPoint (ε k).ofConv X.coaction w) = G.toForm u w - a * H.toForm u w
      rw [compact_fixed_invariance ε hreal G, compact_fixed_invariance ε hreal H]
    · intro z u w
      change G.toForm (X.action z u) w - a * H.toForm (X.action z u) w =
        G.toForm u (-X.action (γ.lie z) w) - a * H.toForm u (-X.action (γ.lie z) w)
      rw [G.lieInvariant, H.lieInvariant]
  have hcomplex : G.toForm = a • H.toForm := sub_eq_zero.mp hzero
  obtain ⟨r, hr⟩ := scalar_real_of_hermitian H.toForm G.toForm H.hermitian G.hermitian hH hcomplex
  refine ⟨r, ?_, hr ▸ hcomplex⟩
  intro hr0
  apply hG
  simp only [hr, hr0, Complex.ofReal_zero, zero_smul] at hcomplex
  exact hcomplex

include hε hreal in
/-- The isotypic restriction of a nondegenerate form is nondegenerate
when the given compact type admits a positive reference form. -/
theorem pair_isotypic_nondegenerate_of_positive_compact_type
    (H : X.InvariantHermitianForm γ) (hH : H.toForm.Nondegenerate)
    (hss : Representation.IsSemisimpleRepresentation ((pointRepresentation X.coaction).comp ε))
    (τ : CompactType A₀)
    (p : (Fin τ.dim → ℂ) →ₗ⋆[ℂ] (Fin τ.dim → ℂ) →ₗ[ℂ] ℂ)
    (hp : p.IsSymm)
    (hpinv : ∀ k v w, p (atPoint (ε k).ofConv τ.action v)
      (atPoint (ε k).ofConv τ.action w) = p v w)
    (hpos : ∀ v, v ≠ 0 → 0 < (p v v).re) :
    (H.toForm.domRestrict₁₂ (τ.isotypic X.coaction) (τ.isotypic X.coaction)).Nondegenerate :=
  by
    let δ := (pointRepresentation τ.action).comp ε
    let ξ := (pointRepresentation X.coaction).comp ε
    letI : Representation.IsIrreducible δ := restriction_irreducible ε hε τ.action τ.simple
    letI : Representation.IsSemisimpleRepresentation ξ := hss
    have he : ClassicalFPP.isotypic δ ξ = τ.isotypic X.coaction :=
      (restriction_isotypic ε hε τ.action X.coaction).trans (τ.evaluation_range X.coaction)
    rw [← he]
    exact isotypic_nondegenerate_of_positive_reference δ ξ p hp hpos hpinv H.toForm hH
      H.hermitian (compact_fixed_invariance ε hreal H)

private theorem exists_nonisotropic_of_isotypic_nondegenerate
    (H : X.InvariantHermitianForm γ) (τ : CompactType A₀) (hτ : τ.Occurs X.coaction)
    (hnd : (H.toForm.domRestrict₁₂ (τ.isotypic X.coaction) (τ.isotypic X.coaction)).Nondegenerate) :
    ∃ v : X.V, v ∈ τ.isotypic X.coaction ∧ H.toForm v v ≠ 0 := by
  let S := τ.isotypic X.coaction
  letI : Nontrivial S := τ.isotypic_nontrivial_of_occurs X.coaction hτ
  have he : ∃ v : S, H.toForm v.val v.val ≠ 0 := by
    by_contra! hn
    have hz : H.toForm.domRestrict₁₂ S S = 0 :=
      sesquilinear_eq_zero_of_diagonal _ hn
    obtain ⟨v, hv⟩ := exists_ne (0 : S)
    apply hv
    apply hnd.1 v
    intro w
    change (H.toForm.domRestrict₁₂ S S) v w = 0
    rw [hz]
    rfl
  obtain ⟨v, hv⟩ := he
  exact ⟨v.val, v.property, hv⟩

include hε hreal in
/-- An occurring compact type with a positive reference form contains
a nonisotropic vector for each nonzero invariant Hermitian form. -/
theorem pair_occurring_type_nonisotropic_of_positive_compact_type
    (H : X.InvariantHermitianForm γ) (hX : X.IsIrreducible) (hH : H.toForm ≠ 0)
    (hss : Representation.IsSemisimpleRepresentation ((pointRepresentation X.coaction).comp ε))
    (τ : CompactType A₀) (hτ : τ.Occurs X.coaction)
    (p : (Fin τ.dim → ℂ) →ₗ⋆[ℂ] (Fin τ.dim → ℂ) →ₗ[ℂ] ℂ)
    (hp : p.IsSymm)
    (hpinv : ∀ k v w, p (atPoint (ε k).ofConv τ.action v)
      (atPoint (ε k).ofConv τ.action w) = p v w)
    (hpos : ∀ v, v ≠ 0 → 0 < (p v v).re) :
    ∃ v : X.V, v ∈ τ.isotypic X.coaction ∧ H.toForm v v ≠ 0 :=
  exists_nonisotropic_of_isotypic_nondegenerate H τ hτ
    (pair_isotypic_nondegenerate_of_positive_compact_type ε hε hreal H
      (pair_nondegenerate_of_irreducible ε hε hreal H hX hH) hss τ p hp hpinv hpos)

variable [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

include hε hreal in
/-- Full compact isotypic spaces have nondegenerate restrictions for
invariant pair forms. -/
theorem pair_isotypic_nondegenerate (H : X.InvariantHermitianForm γ)
    (hc : ∀ a : ℂ ⊗[ℝ] A₀, Continuous fun k ↦ (ε k).ofConv a)
    (hH : H.toForm.Nondegenerate) (τ : CompactType A₀) :
    (H.toForm.domRestrict₁₂ (τ.isotypic X.coaction) (τ.isotypic X.coaction)).Nondegenerate :=
  τ.isotypic_nondegenerate_of_compactPoints X.coaction ε hε hc H.toForm hH H.hermitian
    (compact_fixed_invariance ε hreal H)

include hε hreal in
/-- Every occurring compact type contains a nonisotropic vector for a
nonzero invariant Hermitian form on an irreducible joint module. -/
theorem pair_occurring_type_has_nonisotropic_vector (H : X.InvariantHermitianForm γ)
    (hc : ∀ a : ℂ ⊗[ℝ] A₀, Continuous fun k ↦ (ε k).ofConv a)
    (hX : X.IsIrreducible) (hH : H.toForm ≠ 0)
    (τ : CompactType A₀) (hτ : τ.Occurs X.coaction) :
    ∃ v : X.V, v ∈ τ.isotypic X.coaction ∧ H.toForm v v ≠ 0 :=
  exists_nonisotropic_of_isotypic_nondegenerate H τ hτ
    (pair_isotypic_nondegenerate ε hε hreal H hc
      (pair_nondegenerate_of_irreducible ε hε hreal H hX hH) τ)

include hε hreal in
/-- Two nonzero invariant Hermitian forms on an irreducible admissible
joint module differ by a nonzero real scalar. -/
theorem pair_exists_nonzero_real_scalar
    (H G : X.InvariantHermitianForm γ)
    (hc : ∀ a : ℂ ⊗[ℝ] A₀, Continuous fun k ↦ (ε k).ofConv a)
    (hX : X.IsIrreducible) (hadm : HasFiniteMultiplicities X.coaction)
    (hH : H.toForm ≠ 0) (hG : G.toForm ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ G.toForm = (r : ℂ) • H.toForm := by
  letI := hX.1
  letI := X.coaction
  obtain ⟨τ, hτ⟩ := exists_occurring_compactType X.coaction
  obtain ⟨p, hp, hpinv, hpos⟩ := exists_positive_invariant_form_of_compactPoints ε hc τ.action
  exact pair_forms_scalar_of_positive_compact_type ε hε hreal H G hX hadm hH hG
    (restriction_semisimple ε hε (CompactHecke.isLinearlyReductive_of_compactPoints ε hc hε)
      X.coaction) τ hτ p hp hpinv hpos

end ClassicalFPP.Representations.InvariantHermitianForm

namespace ClassicalFPP.Representations

universe u

variable {A₁ A₂ g h : Type u}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates (ℂ ⊗[ℝ] A₁) g} [P.Presentation] {Q : GKCoordinates (ℂ ⊗[ℝ] A₂) h} [Q.Presentation]
  (X : Representations.{u} P) (Y : Representations.{u} Q)
  (γ₁ : PairConjugation P) (γ₂ : PairConjugation Q)

/-- Factorization of an invariant form through the algebraic scalar uniqueness
on its first factor. -/
theorem pair_factor_invariantHermitianForm_of_scalar
    (hscalar : ∀ H G : X.InvariantHermitianForm γ₁,
      H.toForm ≠ 0 → G.toForm ≠ 0 → ∃ r : ℝ, r ≠ 0 ∧ G.toForm = (r : ℂ) • H.toForm)
    (b : (X.V ⊗[ℂ] Y.V) →ₗ⋆[ℂ] (X.V ⊗[ℂ] Y.V) →ₗ[ℂ] ℂ)
    (hb : b.IsSymm) (hne : b ≠ 0)
    (hK₁ : ∀ (p : WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ)) v v' w w',
      b (atPoint (γ₁.coordinate.point p).ofConv X.coaction v ⊗ₜ[ℂ] w)
        (atPoint p.ofConv X.coaction v' ⊗ₜ[ℂ] w') = b (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w'))
    (hL₁ : ∀ (z : g) v v' w w',
      b (X.action z v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') =
        b (v ⊗ₜ[ℂ] w) ((-X.action (γ₁.lie z) v') ⊗ₜ[ℂ] w'))
    (hK₂ : ∀ (p : WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ)) v v' w w',
      b (v ⊗ₜ[ℂ] atPoint (γ₂.coordinate.point p).ofConv Y.coaction w)
        (v' ⊗ₜ[ℂ] atPoint p.ofConv Y.coaction w') = b (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w'))
    (hL₂ : ∀ (z : h) v v' w w',
      b (v ⊗ₜ[ℂ] Y.action z w) (v' ⊗ₜ[ℂ] w') =
        b (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] (-Y.action (γ₂.lie z) w'))) :
    ∃ (H : X.InvariantHermitianForm γ₁) (G : Y.InvariantHermitianForm γ₂),
      H.toForm ≠ 0 ∧ G.toForm ≠ 0 ∧
      ∀ v v' w w', b (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') = H.toForm v v' * G.toForm w w' := by
  obtain ⟨v₀, w₀, hd⟩ := exists_pureTensor_diagonal_ne_zero b hne
  let H (w : Y.V) : X.InvariantHermitianForm γ₁ :=
    { toForm := leftTensorForm b w
      hermitian := leftTensorForm_symm b hb w
      lieInvariant := fun z v v' ↦ hL₁ z v v' w w
      compactInvariant := fun p v v' ↦ hK₁ p v v' w w }
  have hH : (H w₀).toForm ≠ 0 := by
    intro hz
    exact hd (congrArg (fun f : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ ↦ f v₀ v₀) hz)
  have hprop (w : Y.V) : ∃ c : ℂ, leftTensorForm b w = c • (H w₀).toForm := by
    by_cases hz : (H w).toForm = 0
    · exact ⟨0, by change (H w).toForm = _; rw [hz, zero_smul]⟩
    · obtain ⟨r, _, hr⟩ := hscalar (H w₀) (H w) hH hz
      exact ⟨(r : ℂ), hr⟩
  let d := b (v₀ ⊗ₜ[ℂ] w₀) (v₀ ⊗ₜ[ℂ] w₀)
  have hds : (starRingEnd ℂ) d = d := hb.eq _ _
  have his : (starRingEnd ℂ) d⁻¹ = d⁻¹ := by rw [map_inv₀, hds]
  let q := d⁻¹ • rightTensorForm b v₀
  have hq : q.IsSymm := by
    refine ⟨fun w w' ↦ ?_⟩
    change (starRingEnd ℂ) (d⁻¹ * b (v₀ ⊗ₜ[ℂ] w) (v₀ ⊗ₜ[ℂ] w')) =
      d⁻¹ * b (v₀ ⊗ₜ[ℂ] w') (v₀ ⊗ₜ[ℂ] w)
    rw [map_mul, his, hb.eq]
  let G : Y.InvariantHermitianForm γ₂ :=
    { toForm := q
      hermitian := hq
      lieInvariant := by
        intro z w w'
        change d⁻¹ * b (v₀ ⊗ₜ[ℂ] Y.action z w) (v₀ ⊗ₜ[ℂ] w') =
          d⁻¹ * b (v₀ ⊗ₜ[ℂ] w) (v₀ ⊗ₜ[ℂ] (-Y.action (γ₂.lie z) w'))
        rw [hL₂]
      compactInvariant := by
        intro p w w'
        change d⁻¹ * b (v₀ ⊗ₜ[ℂ] atPoint (γ₂.coordinate.point p).ofConv Y.coaction w)
          (v₀ ⊗ₜ[ℂ] atPoint p.ofConv Y.coaction w') =
            d⁻¹ * b (v₀ ⊗ₜ[ℂ] w) (v₀ ⊗ₜ[ℂ] w')
        rw [hK₂] }
  have hG : G.toForm w₀ w₀ = 1 := inv_mul_cancel₀ hd
  refine ⟨H w₀, G, hH, ?_, ?_⟩
  · intro hz
    exact one_ne_zero (hG.symm.trans (by rw [hz]; rfl))
  · exact sesquilinear_tensor_factorization b (H w₀).toForm v₀ hd hprop


variable {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ε : K →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
  (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
  (hreal : ∀ k, γ₁.coordinate.point (ε k) = ε k)
  (hc : ∀ a : ℂ ⊗[ℝ] A₁, Continuous fun k ↦ (ε k).ofConv a)

include ε hε hreal hc in
/-- A nonzero invariant Hermitian form on the tensor product factors
when the first algebraic joint module is irreducible and admissible.
The two pair Lie algebras may be reductive, with arbitrary centers. -/
theorem pair_factor_invariantHermitianForm
    (hX : X.IsIrreducible) (hadm : HasFiniteMultiplicities X.coaction)
    (b : (X.V ⊗[ℂ] Y.V) →ₗ⋆[ℂ] (X.V ⊗[ℂ] Y.V) →ₗ[ℂ] ℂ)
    (hb : b.IsSymm) (hne : b ≠ 0)
    (hK₁ : ∀ (p : WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ)) v v' w w',
      b (atPoint (γ₁.coordinate.point p).ofConv X.coaction v ⊗ₜ[ℂ] w)
        (atPoint p.ofConv X.coaction v' ⊗ₜ[ℂ] w') = b (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w'))
    (hL₁ : ∀ (z : g) v v' w w',
      b (X.action z v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') =
        b (v ⊗ₜ[ℂ] w) ((-X.action (γ₁.lie z) v') ⊗ₜ[ℂ] w'))
    (hK₂ : ∀ (p : WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ)) v v' w w',
      b (v ⊗ₜ[ℂ] atPoint (γ₂.coordinate.point p).ofConv Y.coaction w)
        (v' ⊗ₜ[ℂ] atPoint p.ofConv Y.coaction w') = b (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w'))
    (hL₂ : ∀ (z : h) v v' w w',
      b (v ⊗ₜ[ℂ] Y.action z w) (v' ⊗ₜ[ℂ] w') =
        b (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] (-Y.action (γ₂.lie z) w'))) :
    ∃ (H : X.InvariantHermitianForm γ₁) (G : Y.InvariantHermitianForm γ₂),
      H.toForm ≠ 0 ∧ G.toForm ≠ 0 ∧
      ∀ v v' w w', b (v ⊗ₜ[ℂ] w) (v' ⊗ₜ[ℂ] w') = H.toForm v v' * G.toForm w w' :=
  pair_factor_invariantHermitianForm_of_scalar X Y γ₁ γ₂
    (fun H G hH hG ↦ InvariantHermitianForm.pair_exists_nonzero_real_scalar
      ε hε hreal H G hc hX hadm hH hG) b hb hne hK₁ hL₁ hK₂ hL₂

end ClassicalFPP.Representations
