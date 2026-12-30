import ClassicalFPP.ConnectedLieSubspaces
import ClassicalFPP.RationalComoduleProduct
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.HighestWeightLowering

noncomputable section

open LieAlgebra LieModule TauCeti.Comodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 300000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.RationalComodule

attribute [local instance 100] LieRing.ofAssociativeRing

variable {B : Type*} [CommRing B] [HopfAlgebra ℂ B]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  (hB : AlgebraicPointsSeparate B) (hconn : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [TauCeti.Comodule ℂ B V] [TauCeti.Comodule ℂ B W]

include hB hconn

/-- For a connected point-separated algebraic group, intertwining all
algebraic tangent actions implies rational equivariance. -/
theorem colinear_of_lieIntertwining_of_connected (f : V →ₗ[ℂ] W)
    (hf : ∀ D : AlgebraicGroupLieAlgebra ℂ B, ∀ v : V,
      f (lieAction V D v) = lieAction W D (f v)) :
    (f.rTensor B).comp (coact (R := ℂ) (C := B)) =
      (coact (R := ℂ) (C := B)).comp f := by
  let c : TauCeti.Comodule ℂ B V := inferInstance
  let d : TauCeti.Comodule ℂ B W := inferInstance
  letI := product c d
  have hs : ∀ D : AlgebraicGroupLieAlgebra ℂ B, ∀ x : V × W,
      x ∈ f.graph → lieAction (V × W) D x ∈ f.graph := by
    intro D x hx
    change x.2 = f x.1 at hx
    change (lieAction (V × W) D x).2 = f (lieAction (V × W) D x).1
    exact (differential_natural D (productSnd c d) x).symm.trans
      ((congrArg (fun w ↦ lieAction W D w) hx).trans
        ((hf D x.1).symm.trans (congrArg f (differential_natural D (productFst c d) x))))
  let N := lieStableSubcomoduleOfConnected hB hconn f.graph hs
  apply colinear_of_algebraicPoints hB
  intro p v
  let x : N := ⟨(v, f v), rfl⟩
  have hm : atPoint p (product c d) (v, f v) ∈ f.graph := by
    have he : atPoint p (product c d) (v, f v) =
        ((atPoint p N.instComodule x : N) : V × W) :=
      atPoint_natural p N.subtype.toLinearMap N.subtype.map_coact x
    exact he.symm ▸ (atPoint p N.instComodule x).property
  change (atPoint p (product c d) (v, f v)).2 =
    f (atPoint p (product c d) (v, f v)).1 at hm
  exact ((atPoint_natural p (productSnd c d).toLinearMap
    (productSnd c d).map_coact (v, f v)).trans
      (hm.trans (congrArg f (atPoint_natural p (productFst c d).toLinearMap
        (productFst c d).map_coact (v, f v)).symm))).symm

local instance : LieRingModule (AlgebraicGroupLieAlgebra ℂ B) V :=
  LieRingModule.compLieHom V (lieAction V)
local instance : LieModule ℂ (AlgebraicGroupLieAlgebra ℂ B) V :=
  LieModule.compLieHom V (lieAction V)
local instance : LieRingModule (AlgebraicGroupLieAlgebra ℂ B) W :=
  LieRingModule.compLieHom W (lieAction W)
local instance : LieModule ℂ (AlgebraicGroupLieAlgebra ℂ B) W :=
  LieModule.compLieHom W (lieAction W)

/-- A simple rational representation of the original connected algebraic
group is irreducible under its full algebraic tangent Lie algebra. -/
theorem lieIrreducible_of_simple_of_connected
    (hsimple : Nontrivial V ∧ ∀ S : TauCeti.Subcomodule ℂ B V, S = ⊥ ∨ S = ⊤) :
    LieModule.IsIrreducible ℂ (AlgebraicGroupLieAlgebra ℂ B) V := by
  letI := hsimple.1
  apply LieModule.IsIrreducible.mk
  intro S hS
  let N := lieStableSubcomoduleOfConnected hB hconn S.toSubmodule
    (fun D v hv ↦ S.lie_mem (x := D) hv)
  rcases hsimple.2 N with hb | ht
  · exact (hS (LieSubmodule.toSubmodule_injective
      (TauCeti.Subcomodule.toSubmodule_eq_bot.mpr hb))).elim
  · exact LieSubmodule.toSubmodule_injective (TauCeti.Subcomodule.toSubmodule_eq_top.mpr ht)

/-- The existing algebraic highest-weight uniqueness isomorphism is
rational for the original connected group and sends the specified
highest vector to the specified highest vector. -/
theorem exists_rationalEquiv_of_same_highestWeight
    (hV : Nontrivial V ∧ ∀ S : TauCeti.Subcomodule ℂ B V, S = ⊥ ∨ S = ⊤)
    (hW : Nontrivial W ∧ ∀ S : TauCeti.Subcomodule ℂ B W, S = ⊥ ∨ S = ⊤)
    (n b : LieSubalgebra ℂ (AlgebraicGroupLieAlgebra ℂ B))
    (hspan : n.toSubmodule ⊔ b.toSubmodule = ⊤)
    (H : AlgebraicGroupLieAlgebra ℂ B) {J : Type*} (α : J → ℂ)
    (hpos : ∀ j, 0 < (α j).re)
    (hn : n.toSubmodule ≤ ⨆ j, (LieAlgebra.ad ℂ (AlgebraicGroupLieAlgebra ℂ B) H).eigenspace (-α j))
    (z : ℂ) (v : V) (w : W) (hv : v ≠ 0) (hw : w ≠ 0)
    (hHv : lieAction V H v = z • v) (hHw : lieAction W H w = z • w)
    (hb : ∀ Y ∈ b, ∃ c : ℂ, lieAction V Y v = c • v ∧ lieAction W Y w = c • w) :
    ∃ e : V ≃ₗ[ℂ] W, e v = w ∧
      (e.toLinearMap.rTensor B).comp (coact (R := ℂ) (C := B)) =
        (coact (R := ℂ) (C := B)).comp e.toLinearMap := by
  letI : LieModule.IsIrreducible ℂ (AlgebraicGroupLieAlgebra ℂ B) V :=
    lieIrreducible_of_simple_of_connected hB hconn hV
  letI : LieModule.IsIrreducible ℂ (AlgebraicGroupLieAlgebra ℂ B) W :=
    lieIrreducible_of_simple_of_connected hB hconn hW
  obtain ⟨e, he⟩ := exists_lieModuleEquiv_of_same_highestWeight n b hspan H α hpos hn
    z v w hv hw hHv hHw hb
  exact ⟨e.toLinearEquiv, he, colinear_of_lieIntertwining_of_connected hB hconn
    e.toLinearEquiv.toLinearMap (fun D x ↦ e.map_lie D x)⟩

end ClassicalFPP.RationalComodule
