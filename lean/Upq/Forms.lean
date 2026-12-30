import Upq.Statement
import ClassicalFPP.SectionFourReductiveProductWitness
import ClassicalFPP.SectionFourReductiveHermitianFactors
import ClassicalFPP.RationalCompactAlgebraicPositivity
import ClassicalFPP.HermitianRestriction

/-! # The normalized invariant form

The scalar comparison for a reductive pair and the nondegeneracy of each
isotypic restriction are those of ClassicalFPP. In particular these
statements do not require the derived Lie algebra to equal the full one. -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct
namespace Upq.UnitaryPair

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {p q : ℕ} (G : UnitaryPair p q) (X : Representations.{0} G.pair)

theorem nonnegative_iff (H : G.Form X) (μ : Dominant p q) :
    G.NonnegativeAt X H μ ↔ ¬ G.NegativeAt X H μ := by
  simp [NonnegativeAt,NegativeAt]

theorem PositiveAt.nonnegative {G : UnitaryPair p q} {X : Representations.{0} G.pair}
    {H : G.Form X} {μ} (h : G.PositiveAt X H μ) : G.NonnegativeAt X H μ := by
  intro v hv
  by_cases h₀ : v = 0
  · simp [h₀]
  exact (h v hv h₀).le

theorem occurs_iff_space_ne_bot (μ : Dominant p q) : G.Occurs X μ ↔ G.space X μ ≠ ⊥ :=
  ⟨fun h ↦ Submodule.nontrivial_iff_ne_bot.mp
    ((G.rep μ).isotypic_nontrivial_of_occurs X.coaction h),
    fun h ↦ Classical.byContradiction fun ha ↦ h ((G.rep μ).isotypic_eq_bot_of_absent X.coaction ha)⟩

theorem occurs_of_mem_space {μ : Dominant p q} {v : X.V} (h : v ∈ G.space X μ) (hv : v ≠ 0) :
    G.Occurs X μ :=
  SectionFour.rationalCompactType_occurs_of_isotypic_ne_zero X.coaction (G.rep μ) h hv

theorem occurs_of_negative (H : G.Form X) {μ : Dominant p q} (h : G.NegativeAt X H μ) :
    G.Occurs X μ := by
  obtain ⟨v,hv,hn⟩ := h
  exact G.occurs_of_mem_space X hv (by rintro rfl; simp at hn)

theorem exists_vector_of_occurs {τ : Dominant p q} (ho : G.Occurs X τ) :
    ∃ v ∈ G.space X τ, v ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot ((G.occurs_iff_space_ne_bot X _).mp ho)

theorem form_ne_zero (H : G.Form X) {τ : Dominant p q}
    (ho : G.Occurs X τ) (hn : G.PositiveAt X H τ) : H.toForm ≠ 0 := by
  obtain ⟨v, hv, hne⟩ := G.exists_vector_of_occurs X ho
  intro hz
  exact (hn v hv hne).ne' (by rw [hz]; rfl)

/-- The normalization on a single occurring type determines the sign on the
whole module whenever there is a positive invariant form. -/
theorem normalized_positive (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (H : G.Form X) (τ : Dominant p q) (ho : G.Occurs X τ) (hn : G.PositiveAt X H τ)
    (hu : X.IsUnitarizable G.context.conjugation) :
    ∀ v : X.V, v ≠ 0 → 0 < (H.toForm v v).re := by
  obtain ⟨B, hB⟩ := hu
  have hB0 : B.toForm ≠ 0 := G.form_ne_zero X B ho (fun v _ ↦ hB v)
  obtain ⟨r, _, he⟩ := Representations.InvariantHermitianForm.pair_exists_nonzero_real_scalar
    G.points G.separate G.real B H G.continuous hi (X.admissible hc) hB0 (G.form_ne_zero X H ho hn)
  have hdiag (v : X.V) : (H.toForm v v).re = r * (B.toForm v v).re := by
    rw [he,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,Complex.re_ofReal_mul]
  obtain ⟨u, hu, hu0⟩ := G.exists_vector_of_occurs X ho
  have hr := pos_of_mul_pos_left ((hn u hu hu0).trans_eq (hdiag u)) (hB u hu0).le
  exact fun v hv ↦ (mul_pos hr (hB v hv)).trans_eq (hdiag v).symm

/-- The necessary implication of Theorem 1.1. Neither shifted integrality
nor a restriction on the multiplicity of the other types is needed. -/
theorem firstTests_of_unitary (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (H : G.Form X) (τ : Dominant p q) (ho : G.Occurs X τ) (hn : G.PositiveAt X H τ)
    (hu : X.IsUnitarizable G.context.conjugation) : G.FirstTests X H τ :=
  fun μ _ ↦ PositiveAt.nonnegative (G := G) (X := X) (H := H) (μ := μ)
    (fun v _ ↦ G.normalized_positive X hc hi H τ ho hn hu v)

theorem nondegenerate (hi : X.IsIrreducible)
    (H : G.Form X) {τ : Dominant p q} (ho : G.Occurs X τ) (hn : G.PositiveAt X H τ) :
    H.toForm.Nondegenerate :=
  Representations.InvariantHermitianForm.pair_nondegenerate_of_irreducible
    G.points G.separate G.real H hi (G.form_ne_zero X H ho hn)

/-- Nonnegativity on a full isotypic component implies strict positivity
of its restriction when the original invariant form is nondegenerate. -/
theorem positive_at (H : G.Form X) (hH : H.toForm.Nondegenerate)
    (μ : Dominant p q) (hμ : G.NonnegativeAt X H μ) : G.PositiveAt X H μ := by
  let S := G.space X μ
  let := Module.restrictScalars ℝ ℂ S
  let := IsScalarTower.restrictScalars ℝ ℂ S
  have hnd : (H.toForm.domRestrict₁₂ S S).Nondegenerate :=
    Representations.InvariantHermitianForm.pair_isotypic_nondegenerate
      G.points G.separate G.real H G.continuous hH (G.rep μ)
  intro v hv hv0
  exact positive_of_nonnegative _ (H.hermitian.domRestrict S) hnd
    (fun w ↦ hμ w.val w.property) ⟨v, hv⟩ (fun h ↦ hv0 (congrArg Subtype.val h))

theorem point_isotypic_eq {σ τ : CompactType G.A₀}
    (e : Representation.Equiv ((pointRepresentation σ.action).comp G.points)
      ((pointRepresentation τ.action).comp G.points)) :
    τ.isotypic X.coaction = σ.isotypic X.coaction := by
  rw [compactType_isotypic_eq_point_isotypic G.points G.separate τ,
    compactType_isotypic_eq_point_isotypic G.points G.separate σ]
  exact isotypic_source_equiv_eq e _

/-- Passing to a chosen highest weight representative preserves the full
rational isotypic subspace. -/
theorem exists_label (σ : CompactType G.A₀) :
    ∃ μ, G.space X μ = σ.isotypic X.coaction := by
  obtain ⟨ξ, hξ, e, he⟩ := G.highest.2 σ
  let μ : Dominant p q := ⟨ξ, hξ⟩
  let := σ.action
  let := (G.rep μ).action
  exact ⟨μ, G.point_isotypic_eq X (σ := σ) (τ := G.rep μ)
    (pointEquivOfBijectiveRationalHom G.points σ.action (G.rep μ).action
      ⟨e.toLinearMap,he.symm⟩ e.bijective)⟩

theorem real_invariant (H : G.Form X) (k : G.K) (v w : X.V) :
    H.toForm (atPoint (G.points k).ofConv X.coaction v)
      (atPoint (G.points k).ofConv X.coaction w) = H.toForm v w := by
  simpa only [G.real] using H.compactInvariant (G.points k) v w

/-- Orthogonality and the internal direct sum of rational compact types. -/
theorem positive_of_all (H : G.Form X)
    (h : ∀ μ, G.PositiveAt X H μ) : ∀ v : X.V, v ≠ 0 → 0 < (H.toForm v v).re := by
  apply CompactType.positive_of_isotypic_positive G.points G.separate
    G.algebraic.linearReductivity
    X.coaction (fun σ ↦ exists_positive_invariant_form_of_compactPoints
      G.points G.continuous σ.action) H.toForm (G.real_invariant X H)
  intro σ
  obtain ⟨μ, hμ⟩ := G.exists_label X σ
  rw [← hμ]
  exact h μ

/-- The last passage from isotypic nonnegativity to unitarity in Section 20. -/
theorem unitary_of_no_negative (hi : X.IsIrreducible)
    (H : G.Form X) (τ : Dominant p q) (ho : G.Occurs X τ) (hn : G.PositiveAt X H τ)
    (h : ∀ μ, ¬ G.NegativeAt X H μ) : X.IsUnitarizable G.context.conjugation :=
  ⟨H, G.positive_of_all X H fun μ ↦ G.positive_at X H
    (G.nondegenerate X hi H ho hn) μ ((G.nonnegative_iff X H μ).mpr (h μ))⟩

end Upq.UnitaryPair
