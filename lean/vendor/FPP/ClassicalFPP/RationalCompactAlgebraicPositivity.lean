import ClassicalFPP.ExactCompactMultiplicities
import ClassicalFPP.CompactOrthogonality
import ClassicalFPP.HermitianSignature
import ClassicalFPP.SeparatingPointRestriction

noncomputable section

open Representation WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct MonoidAlgebra

namespace ClassicalFPP.CompactType

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] Semiring.toNonAssocSemiring

universe u

variable {A₀ K : Type*} {V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [Group K]
  [AddCommGroup V] [Module ℂ V]

local notation "A" => ℂ ⊗[ℝ] A₀

/-- An invariant Hermitian form pairs inequivalent rational compact types orthogonally
when the second type admits a positive invariant reference form. -/
theorem isotypic_orthogonal_of_algebraic_reference
    (ε : K →* WithConv (A →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
    (τ σ : CompactType A₀)
    [IsEmpty (Representation.Equiv
      ((RationalComodule.pointRepresentation τ.action).comp ε)
      ((RationalComodule.pointRepresentation σ.action).comp ε))]
    (c : RationalRepresentation A₀ V)
    (p : (Fin σ.dim → ℂ) →ₗ⋆[ℂ] (Fin σ.dim → ℂ) →ₗ[ℂ] ℂ)
    (hp : p.IsSymm)
    (hpos : ∀ w, w ≠ 0 → 0 < (p w w).re)
    (hpinv : ∀ k : K, ∀ v w,
      p (RationalComodule.atPoint (ε k).ofConv σ.action v)
        (RationalComodule.atPoint (ε k).ofConv σ.action w) = p v w)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hbinv : ∀ k : K, ∀ v w,
      b (RationalComodule.atPoint (ε k).ofConv c v)
        (RationalComodule.atPoint (ε k).ofConv c w) = b v w)
    (x y : V) (hx : x ∈ τ.isotypic c) (hy : y ∈ σ.isotypic c) :
    b x y = 0 := by
  letI := τ.action
  letI := σ.action
  letI := c
  letI : Nontrivial (Fin τ.dim → ℂ) := τ.simple.1
  letI : Nontrivial (Fin σ.dim → ℂ) := σ.simple.1
  have hA : AlgebraicPointsSeparate A :=
    fun a b h ↦ hε a b fun k ↦ h (ε k).ofConv
  letI : Representation.IsIrreducible (RationalComodule.pointRepresentation τ.action) :=
    RationalComodule.pointRepresentation_irreducible hA τ.action τ.simple.2
  letI : Representation.IsIrreducible (RationalComodule.pointRepresentation σ.action) :=
    RationalComodule.pointRepresentation_irreducible hA σ.action σ.simple.2
  let δ := (RationalComodule.pointRepresentation τ.action).comp ε
  let η := (RationalComodule.pointRepresentation σ.action).comp ε
  let ρ := (RationalComodule.pointRepresentation c).comp ε
  letI : Representation.IsIrreducible δ :=
    RationalComodule.restriction_irreducible ε hε τ.action τ.simple
  letI : Representation.IsIrreducible η :=
    RationalComodule.restriction_irreducible ε hε σ.action σ.simple
  have heτ : ClassicalFPP.isotypic δ ρ = τ.isotypic c := by
    exact (RationalComodule.restriction_isotypic ε hε τ.action c).trans
      (τ.evaluation_range c)
  have heσ : ClassicalFPP.isotypic η ρ = σ.isotypic c := by
    exact (RationalComodule.restriction_isotypic ε hε σ.action c).trans
      (σ.evaluation_range c)
  exact ClassicalFPP.isotypic_orthogonal_of_positive_reference δ η p hp hpos
    (fun k v w ↦ hpinv k v w) ρ b (fun k v w ↦ hbinv k v w)
    x y (heτ.symm ▸ hx) (heσ.symm ▸ hy)

/-- A form positive on every rational compact isotypic summand is positive on
the whole representation. The proof uses only algebraic points and the
internal direct sum of rational compact types. -/
theorem positive_of_isotypic_positive
    (ε : K →* WithConv (A →ₐ[ℂ] ℂ))
    (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
    (hred : IsLinearlyReductive.{u} A)
    (c : RationalRepresentation A₀ V)
    (href : ∀ τ : CompactType A₀,
      ∃ p : (Fin τ.dim → ℂ) →ₗ⋆[ℂ] (Fin τ.dim → ℂ) →ₗ[ℂ] ℂ,
        p.IsSymm ∧
        (∀ k : K, ∀ v w,
          p (RationalComodule.atPoint (ε k).ofConv τ.action v)
            (RationalComodule.atPoint (ε k).ofConv τ.action w) = p v w) ∧
        ∀ v, v ≠ 0 → 0 < (p v v).re)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hbinv : ∀ k : K, ∀ v w,
      b (RationalComodule.atPoint (ε k).ofConv c v)
        (RationalComodule.atPoint (ε k).ofConv c w) = b v w)
    (hpos : ∀ τ : CompactType A₀, ∀ x : V,
      x ∈ τ.isotypic c → x ≠ 0 → 0 < (b x x).re) :
    ∀ x : V, x ≠ 0 → 0 < (b x x).re := by
  classical
  have hA : AlgebraicPointsSeparate A :=
    fun a b h ↦ hε a b fun k ↦ h (ε k).ofConv
  let I := Quotient (isomorphismSetoid A₀)
  let S : I → Submodule ℂ V := fun t ↦ t.out.isotypic c
  have hS : DirectSum.IsInternal S := isotypic_isInternal hA hred c
  apply ClassicalFPP.positiveDefinite_of_orthogonalDirectSum b S hS
  · intro i j hij x y
    let τ := i.out
    let σ := j.out
    have hempty : IsEmpty (Representation.Equiv
        ((RationalComodule.pointRepresentation τ.action).comp ε)
        ((RationalComodule.pointRepresentation σ.action).comp ε)) := ⟨fun e ↦ by
      apply hij
      rw [← Quotient.out_eq i, ← Quotient.out_eq j]
      apply Quotient.sound
      change Nonempty ((RationalComodule.pointRepresentation τ.action).asModule ≃ₗ[ℂ[WithConv (A →ₐ[ℂ] ℂ)]]
        (RationalComodule.pointRepresentation σ.action).asModule)
      let f := (RationalComodule.restrictionHomEquiv ε hε τ.action σ.action).symm
        e.toIntertwiningMap
      let g := RationalComodule.pointHomEquiv hA τ.action σ.action f
      exact ⟨LinearEquiv.ofBijective
        (Representation.IntertwiningMap.equivLinearMapAsModule _ _ g)
        e.toLinearEquiv.bijective⟩⟩
    obtain ⟨p, hp, hpinv, hppos⟩ := href σ
    exact isotypic_orthogonal_of_algebraic_reference ε hε τ σ c p hp hppos
      hpinv b hbinv x y x.property y.property
  · intro i x hx
    exact hpos i.out x x.property (fun h ↦ hx (Subtype.ext h))

end ClassicalFPP.CompactType
