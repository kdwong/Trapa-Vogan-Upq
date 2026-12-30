import Upq.Aq.Postcomposition
import Upq.Aq.InvariantComplex

/-! # A parabolic whose compact Levi contains the lower factor -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}
open Representations CategoryTheory Invariant
local notation "𝔨" => Rows.compactLie G

structure UpperFactor (P : Parabolic G J) where
  S : SplitPair (Rows.pair G) P.compactAtLevi
  compat : P.N.compact.coordinate.toAlgHom = S.res.coordinate.toAlgHom
  fix : ∀ i j, S.a.lie (generator G i j) = generator G i j
  span : ∀ x, S.a.lie x ∈ Submodule.span ℂ (Set.range fun w : Fin p × Fin p ↦ generator G w.1 w.2)
  below : ∀ x, S.b.lie x ∈ P.compactLevi

namespace UpperFactor
set_option maxHeartbeats 700000
variable {P : Parabolic G J} (A : UpperFactor P)
  {V U : Representations.{0} P.N.ambientPair} {Y : Representations.{0} G.pair} {u : UEA p q}
local notation "Γ" => zuckermanFunctor (P := G.pair) (Q := P.N.ambientPair)
  G.algebraic.preservesBracket
  P.N.compact.coordinate.toCoalgHom.toLinearMap
local notation "R" => P.N.stage.restrictAmbientToCompact

include A in
theorem vanish {Z : Type} [AddCommGroup Z] [Module ℂ Z] (f : (𝔨) →ₗ[ℂ] Z)
    (hf : ∀ i j, f (generator G i j) = 0) (x : 𝔨) : f (A.S.a.lie x) = 0 := by
  refine (show Submodule.span ℂ (Set.range fun w : Fin p × Fin p ↦ generator G w.1 w.2) ≤
      LinearMap.ker f from Submodule.span_le.mpr ?_) (A.span x)
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact hf i j

def invariants (Y : Representations.{0} G.pair) :
    G.upperInvariants Y ≃ₗ[ℂ] A.S.inv (G.pair.compactRestrictionFunctor.obj Y) :=
  LinearEquiv.ofEq _ _ (by
    apply Submodule.ext
    intro v
    let ρ : 𝔨 →ₗ[ℂ] Module.End ℂ Y.V := (G.pair.compactRestrictionFunctor.obj Y).action.toLinearMap
    refine Iff.trans ?_ (LieCochain.mem_actionInvariantSubmodule (ρ.comp A.S.a.lie.toLinearMap) v).symm
    constructor
    · intro h
      exact A.vanish (ρ.flip v) h
    · intro h i j
      have he : Y.action (A.S.a.lie (generator G i j)).val v = 0 := h _
      rw [A.fix] at he
      exact he)

def counitEquiv (V : Representations.{0} P.N.ambientPair) :
    G.upperInvariants ((Γ).obj V) ≃ₗ[ℂ] A.S.fixed ((R).obj V) :=
  (A.invariants _).trans (A.S.restrictCounit (Rows.presentation G).preservesBracket ((R).obj V)
    ((RationalInduction.zuckermanLieRestrictionIso (𝔨) P.N.compact A.S.res A.compat
      P.leviPresentation.separates G.algebraic.preservesBracket P.N.ambient_bracket (Rows.adj G) P.compactAtLevi_adj
      (Rows.incl G) P.compactAtLevi_incl G.algebraic.adjoint_differential P.N.ambientPresentation.adjoint_differential
      (Rows.presentation G).preservesBracket).app V))

theorem evaluate (v : G.upperInvariants ((Γ).obj V)) :
    (A.counitEquiv V v).val =
      linearMap ((restrictCompactZuckermanAdjunction P.N.compact G.algebraic.preservesBracket).counit.app V) v.val :=
  RationalInduction.zuckermanLieRestrictionIso_counit (𝔨) P.N.compact A.S.res A.compat
    P.leviPresentation.separates G.algebraic.preservesBracket P.N.ambient_bracket (Rows.adj G) P.compactAtLevi_adj
    (Rows.incl G) P.compactAtLevi_incl G.algebraic.adjoint_differential P.N.ambientPresentation.adjoint_differential (Rows.presentation G).preservesBracket V v.val

def edge (V : Representations.{0} P.N.ambientPair) :
    G.upperInvariants ((Γ).obj V) ≃ₗ[ℂ]
      (LieCochain.relativePairTrivial P.compactAtLevi ⟶ A.S.top ((R).obj V)) :=
  (A.counitEquiv V).trans (A.S.fixedEquiv _).symm

theorem edge_eq (v : G.upperInvariants ((Γ).obj V)) :
    A.S.fixedEquiv _ (A.edge V v) = A.counitEquiv V v :=
  (A.S.fixedEquiv _).apply_symm_apply _

section
/-! ## Matrix operators on the augmented edge -/

local notation "Adj" => restrictCompactZuckermanAdjunction P.N.compact G.algebraic.preservesBracket

abbrev matrix (V : Representations.{0} P.N.ambientPair) : UEA p q →ₐ[ℂ] Module.End ℂ V.V :=
  UniversalEnvelopingAlgebra.lift ℂ (V.action.comp G.coords.lie.symm.toLieHom)

def action (V : Representations.{0} P.N.ambientPair) (hu : Commutes u) :
    A.S.top ((R).obj V) ⟶ A.S.top ((R).obj V) :=
  A.S.topMap (V := (R).obj V) (W := (R).obj V) (matrix V u) (by
    intro x v
    change V.V at v
    let ρ : 𝔨 →ₗ[ℂ] Module.End ℂ V.V := ((R).obj V).action.toLinearMap
    let f : 𝔨 →ₗ[ℂ] V.V := (matrix V u).comp (ρ.flip v) - ρ.flip (matrix V u v)
    apply sub_eq_zero.mp
    refine A.vanish f ?_ x
    intro i j
    have he := hu _ (matrix V) i j
    have hh := commutator_eq he v
    rw [LinearMap.zero_apply,add_zero] at hh
    apply sub_eq_zero.mpr
    have hm : Kernel.units (matrix V) (.inl i) (.inl j) =
        ((R).obj V).action (generator G i j) :=
      UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ _
    rw [hm] at hh
    exact hh.symm)

theorem action_natural (f : V ⟶ U) (hu : Commutes u) :
    A.S.topHom ((R).map f) ≫ A.action U hu =
      A.action V hu ≫ A.S.topHom ((R).map f) := by
  apply hom_ext
  apply LinearMap.ext
  intro v
  exact (SectionThree.intertwines_enveloping_lift (V.action.comp G.coords.lie.symm.toLieHom)
    (U.action.comp G.coords.lie.symm.toLieHom) (linearMap f)
    (fun x ↦ (morphism_intertwines f).1 (G.coords.lie.symm x)) u v).symm

theorem at_one (v : G.upperInvariants ((Γ).obj V)) :
    linearMap (A.edge V v) (ULift.up (1 : ℂ)) = linearMap ((Adj).counit.app V) v.val :=
  (congrArg Subtype.val (A.edge_eq v)).trans (A.evaluate v)

theorem edge_map (f : V ⟶ U) (v : G.upperInvariants ((Γ).obj V)) :
    A.edge U (push ((Γ).map f) v) = A.edge V v ≫ A.S.topHom ((R).map f) := by
  apply (A.S.fixedEquiv _).injective
  apply Subtype.ext
  change linearMap (A.edge U _) (ULift.up (1 : ℂ)) =
    linearMap f (linearMap (A.edge V v) (ULift.up (1 : ℂ)))
  rw [A.at_one,A.at_one]
  exact LinearMap.congr_fun (congrArg linearMap ((Adj).counit.naturality f)) v.val

theorem edge_action (hu : Commutes u) (v : G.upperInvariants ((Γ).obj V)) :
    A.edge V (op _ hu v) = A.edge V v ≫ A.action V hu := by
  apply (A.S.fixedEquiv _).injective
  apply Subtype.ext
  change linearMap (A.edge V _) (ULift.up (1 : ℂ)) =
    matrix V u (linearMap (A.edge V v) (ULift.up (1 : ℂ)))
  rw [A.at_one,A.at_one]
  exact SectionThree.intertwines_enveloping_lift (G.coords.matrixAction ((Γ).obj V)) (V.action.comp G.coords.lie.symm.toLieHom)
    (linearMap ((Adj).counit.app V))
    (fun x ↦ (morphism_intertwines ((Adj).counit.app V)).1 (G.coords.lie.symm x)) u v.val
end

section
/-! ## Restricting an injective resolution to the compact Lie algebra -/

variable (D : CategoryTheory.InjectiveResolution V)

/-- FPP's restriction of an injective resolution to the compact Lie algebra. -/
abbrev columns : CategoryTheory.InjectiveResolution ((R).obj V) :=
  RationalInduction.zuckermanLieRestrictionResolution (𝔨) P.N.ambient_bracket
    P.compactAtLevi_adj P.compactAtLevi_incl P.N.ambientPresentation.adjoint_differential V D

theorem columns_zero : (columns D).ι.f 0 = (R).map (D.ι.f 0) := by
  simp only [columns,RationalInduction.zuckermanLieRestrictionResolution,
    RightDerived.mapInjectiveResolution_ι_zero]
  rfl

abbrev complex : Invariant.Complex G :=
  ((Γ).mapHomologicalComplex (ComplexShape.up ℕ)).obj D.cocomplex
end

end UpperFactor

end Upq.Aq

end
