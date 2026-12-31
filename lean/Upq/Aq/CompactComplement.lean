import Upq.Aq.PairMap
import ClassicalFPP.CompactHomAveraging
import ClassicalFPP.NormalizedCompactIntegral

/-! # A direct factor with compact complement preserves injectives -/
noncomputable section
open ClassicalFPP ClassicalFPP.SectionFour CategoryTheory
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
open TauCeti.Comodule CompactHecke
namespace Upq.Aq.Nest
attribute [local instance 100] LieRing.ofAssociativeRing
variable {C B g h : Type} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {P : GKCoordinates C g} {M : GKCoordinates B h}

/-- A distinguished factor of a direct sum. The complementary summand
lies in the image of the compact Lie algebra. -/
structure Factor (M : GKCoordinates B h) (P : GKCoordinates C g) where
  big : ConnectedPair M
  small : ConnectedPair P
  proj : PairMap M P
  incl : PairMap P M
  split : ∀ x, proj.lie (incl.lie x) = x
  bracket : ∀ x y, ⁅x, incl.lie y⁆ = incl.lie ⁅proj.lie x, y⁆
  compact : ∀ x, ∃ D, M.inclusion D = x - incl.lie (proj.lie x)

namespace Factor
variable [R : M.Presentation] [S : P.Presentation] (a : Factor M P)
set_option backward.isDefEq.respectTransparency false

abbrev inflate := a.proj.restrict a.big
abbrev pull := a.incl.restrict a.small
def part : h →ₗ[ℂ] h := a.incl.lie.toLinearMap.comp a.proj.lie.toLinearMap

omit S in
theorem commute (k : B →ₐ[ℂ] ℂ) (x : h) :
    atPoint k M.adjoint (a.part x) = a.part (atPoint k M.adjoint x) := by
  let := finiteTangent M
  let := M.adjoint
  have hf := colinear_of_lieIntertwining_of_connected R.separates a.big a.part (by
    intro D y
    change a.part (coactComponent (tangentFunctional B D) y) =
      coactComponent (tangentFunctional B D) (a.part y)
    rw [R.adjoint_differential, R.adjoint_differential]
    change a.incl.lie (a.proj.lie ⁅M.inclusion D,y⁆) = ⁅_,a.incl.lie _⁆
    rw [a.proj.lie.map_lie,a.bracket]
    rfl)
  exact atPoint_natural k a.part hf x

omit S in
theorem covariant (Y : Representations.{0} M) (k : WithConv (B →ₐ[ℂ] ℂ)) (x : h) (y : Y.V) :
    atPoint k.ofConv Y.coaction (Y.action (a.part x) y) =
      Y.action (a.part (atPoint k.ofConv M.adjoint x)) (atPoint k.ofConv Y.coaction y) := by
  rw [Y.atPoint_action,a.commute]

omit S in
theorem average {Y W : Representations.{0} M} (l : WithConv (B →ₗ[ℂ] ℂ))
    (hl : IsLeftIntegral l) (f : Y.V →ₗ[ℂ] W.V)
    (hf : ∀ x v, f (Y.action (a.incl.lie x) v) = W.action (a.incl.lie x) (f v)) :
    Y.Intertwines W (averageLinearMap Y.coaction W.coaction l f) := by
  let b := averageLinearMap Y.coaction W.coaction l f
  have h := averageLinearMap_colinear Y.coaction W.coaction R.separates l hl f
  refine ⟨?_,h.symm⟩
  intro x y
  have ht := averageLinearMap_intertwines Y.coaction W.coaction M.adjoint
    (Y.action.toLinearMap.comp a.part) (W.action.toLinearMap.comp a.part)
    (a.covariant Y) (a.covariant W) R.separates l f (fun z ↦ hf (a.proj.lie z)) x y
  change b (Y.action (a.part x) y) = W.action (a.part x) (b y) at ht
  obtain ⟨D,hD⟩ := a.compact x
  have hd : b (Y.action (M.inclusion D) y) = W.action (M.inclusion D) (b y) := by
    rw [Y.differential,W.differential]
    change b (LinearMap.tensorComponent (tangentFunctional B D) (Y.coact y)) =
      LinearMap.tensorComponent (tangentFunctional B D) (W.coact (b y))
    have hb : (b.rTensor B) (Y.coact y) = W.coact (b y) := LinearMap.congr_fun h y
    rw [← hb,LinearMap.rTensor_def,LinearMap.tensorComponent_map]
    rfl
  change M.inclusion D = x - a.part x at hD
  rw [hD,map_sub,map_sub,LinearMap.sub_apply,LinearMap.sub_apply,map_sub,ht] at hd
  exact sub_left_inj.mp hd

theorem preserves (hB : IsLinearlyReductive.{0} B) : a.inflate.PreservesInjectiveObjects := by
  constructor
  intro I hI
  constructor
  intro X Y f i hi
  let t : a.pull.obj X ⟶ I :=
    ofMap (linearMap (X := X) (Y := a.inflate.obj I) f) (a.small.intertwines _ (by
      intro x v
      have h := (morphism_intertwines f).1 (a.incl.lie x) v
      change _ = I.action (a.proj.lie (a.incl.lie x)) _ at h
      rw [a.split] at h
      exact h))
  obtain ⟨g,hg⟩ := Injective.factors t (a.pull.map i)
  let l := normalizedLeftIntegral R.separates hB
  refine ⟨ofMap _ (a.average (Y := Y) (W := a.inflate.obj I) l.val l.property.1
    (linearMap (X := a.pull.obj Y) (Y := I) g) ?_),hom_ext ?_⟩
  · intro x v
    change _ = I.action (a.proj.lie (a.incl.lie x)) _
    rw [a.split]
    exact (morphism_intertwines g).1 x v
  · exact averageLinearMap_extend Y.coaction (a.inflate.obj I).coaction X.coaction
      R.separates l.val l.property.2 (linearMap i) (linearMap f)
      (morphism_intertwines i).2.symm (morphism_intertwines f).2.symm (linearMap (X := a.pull.obj Y) (Y := I) g)
      (congrArg (linearMap (X := a.pull.obj X) (Y := I)) hg)

end Factor
end Upq.Aq.Nest
end
