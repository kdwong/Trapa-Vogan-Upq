import SharedGK.Modules.Basic
import SharedGK.LieInduction.Lie
import SharedGK.CharacterTwists.DeterminantData
import SharedGK.CharacterTwists.Twist

/-! Inflation and the determinant of the kernel of an equivariant projection. -/

noncomputable section

open Langlands.HarishChandra
open CategoryTheory ClassicalFPP ClassicalFPP.ABPTV ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace Langlands.RealCoveringGroups.HarishChandraPair.Stable

variable {K g : Type} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {H : HarishChandraPair K g} {U V : LieSubalgebra ℂ g}
  {h : H.Stable U} {l : H.Stable V}

/-- A retraction of the subalgebra $V$ in $U$, equivariant for the
entire algebraic group. In parabolic induction $V$ is the Levi algebra. -/
structure Projection (h : H.Stable U) (l : H.Stable V) where
  le : V ≤ U
  π : U →ₗ⁅ℂ⁆ V
  retraction (v : V) : π (LieSubalgebra.inclusion le v) = v
  equivariant (k : K) (u : U) : π (h.adjoint k u) = l.adjoint k (π u)

namespace Projection

attribute [local instance 100] LieRing.ofAssociativeRing
variable (p : h.Projection l)

abbrev ι : V →ₗ⁅ℂ⁆ U := LieSubalgebra.inclusion p.le

theorem π_embedding (Y : H.group.Lie) : p.π (h.embedding Y) = l.embedding Y :=
  p.retraction (l.embedding Y)

/-- Inflation along the projection. -/
abbrev inflate : GK.{0} l.pair ⥤ GK.{0} h.pair :=
  GK.pullback (MonoidHom.id K) p.π (fun X ↦ by
    refine ⟨X.isGK.1, ?_, ?_⟩
    · intro k u v
      change X.compactAction k (X.lieAction (p.π u) v) =
        X.lieAction (p.π (h.adjoint k u)) (X.compactAction k v)
      rw [p.equivariant]
      exact X.isGK.2.1 k (p.π u) v
    intro Y
    change H.group.HasDifferential X.compactAction Y (X.lieAction (p.π (h.embedding Y)))
    rw [p.π_embedding]
    exact X.isGK.2.2 Y)

/-- Restriction to the Levi algebra. -/
abbrev restrict : GK.{0} h.pair ⥤ GK.{0} l.pair :=
  GK.pullback (MonoidHom.id K) p.ι (fun X ↦
    ⟨X.isGK.1, fun k v ↦ X.isGK.2.1 k (p.ι v), fun Y ↦ X.isGK.2.2 Y⟩)

theorem inflate_lieAction (X : GK.{0} l.pair) (Y : U) (v : X.V) :
    (p.inflate.obj X).lieAction Y v = X.lieAction (p.π Y) v := rfl

theorem inflate_compactAction (X : GK.{0} l.pair) (k : K) (v : X.V) :
    (p.inflate.obj X).compactAction k v = X.compactAction k v := rfl

private abbrev adModule (H : HarishChandraPair K g) : GK.{0} H :=
  ofActions (P := H) (ρ := H.adjoint) (σ := LieAlgebra.ad ℂ g)
    ⟨H.rational, H.map_lie, H.differential⟩

/-- The projection is a morphism for the Levi pair. -/
def projectionMap : p.restrict.obj (adModule h.pair) ⟶ adModule l.pair :=
  GK.ofLinear p.π.toLinearMap p.equivariant (by
    intro x v
    change ↥U at v
    change p.π ⁅p.ι x, v⁆ = ⁅x, p.π v⁆
    rw [p.π.map_lie, show p.π (p.ι x) = x from p.retraction x])

/-- The nilradical as the kernel in the common algebraic category. -/
abbrev radical : GK.{0} l.pair := GK.nullspace p.projectionMap

abbrev radicalInclusion : p.radical.V →ₗ[ℂ] U :=
  GK.linear (GK.inclusion (X := p.restrict.obj (adModule h.pair))
    (p.projectionMap.hom.hom.ker _ _))

theorem radicalInclusion_mem (v : p.radical.V) : p.π (p.radicalInclusion v) = 0 :=
  v.property

def ofKernel (x : U) (hx : p.π x = 0) : p.radical.V := ⟨x, hx⟩

theorem radicalInclusion_injective : Function.Injective p.radicalInclusion :=
  fun _ _ e ↦ Subtype.ext e

instance finite_radical : FiniteDimensional ℂ p.radical.V := by
  let _ := h.pair.finite
  exact Module.Finite.of_injective p.radicalInclusion p.radicalInclusion_injective

theorem radicalInclusion_lie (x : V) (v : p.radical.V) :
    p.radicalInclusion (p.radical.lieAction x v) = ⁅p.ι x, p.radicalInclusion v⁆ := rfl

theorem radicalInclusion_compact (k : K) (v : p.radical.V) :
    p.radicalInclusion (p.radical.compactAction k v) = h.adjoint k (p.radicalInclusion v) := rfl

theorem radical_evaluation (k : K) (v : p.radical.V) :
    atPoint (l.pair.group.point k) p.radical.coaction v = p.radical.compactAction k v :=
  LinearMap.congr_fun (DFunLike.congr_fun p.radical.coaction_action k) v

/-- The normalizing character is the full determinant on the kernel. -/
def determinant : PairCharacter (standard l.pair) :=
  GKCoordinates.determinantCharacter p.radical.coaction p.radical.lieAction
    p.radical.coaction_equations 1

abbrev twist : GK.{0} l.pair ⥤ GK.{0} l.pair :=
  GK.twist (H := l.pair) p.determinant

theorem twist_lieAction (X : GK.{0} l.pair) (Y : V) (v : X.V) :
    (p.twist.obj X).lieAction Y v =
      X.lieAction Y v + LinearMap.trace ℂ p.radical.V (p.radical.lieAction Y) • v := by
  refine (GK.twisted_lieAction p.determinant X Y v).trans ?_
  exact congrArg (fun a : ℂ ↦ X.lieAction Y v + a • v)
    (GKCoordinates.determinantCharacter_one_apply (P := standard l.pair) p.radical.coaction
      p.radical.lieAction p.radical.coaction_equations Y)

theorem twist_compactAction (X : GK.{0} l.pair) (k : K) (v : X.V) :
    (p.twist.obj X).compactAction k v =
      l.pair.group.point k (GKCoordinates.determinantCoefficient p.radical.coaction) •
        X.compactAction k v := by
  refine (GK.twisted_compactAction p.determinant X k v).trans ?_
  exact congrArg (fun a : l.pair.group.Coord ↦ l.pair.group.point k a • X.compactAction k v)
    (GKCoordinates.determinantCharacter_one_value (P := standard l.pair) p.radical.coaction
      p.radical.lieAction p.radical.coaction_equations)

end Projection
end Langlands.RealCoveringGroups.HarishChandraPair.Stable
