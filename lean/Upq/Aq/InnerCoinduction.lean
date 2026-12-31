import Upq.Aq.RationalStages
import Upq.Aq.StageTwist
import AlgebraicFPP.InductionStageTwist
import ClassicalFPP.NormalizedInductionUnique

/-! # Coinduction through the projection onto one block -/
noncomputable section
open ClassicalFPP ClassicalFPP.SectionFour CategoryTheory
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
open ClassicalFPP.SectionSix
namespace Upq.Aq.Nest
attribute [local instance 100] LieRing.ofAssociativeRing
open UnitaryMatrixCoordinates ABPTV
variable {p q r s : ℕ} {A B I : Columns} {G : UnitaryPair p q} {H : UnitaryPair r s}
  {P : Parabolic H A} {Q : Parabolic H B} {R : Parabolic G I}
  {k : Fin B.length} {u : Within Q.layout k p q}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Compatible
open Within
variable (h : Compatible P Q R u)

abbrev incl := LieSubalgebra.inclusion h.finer

include h in
theorem image (x : Q.N.parabolic) :
    x.val ∈ P.N.parabolic ↔ u.extract G x ∈ R.N.parabolic := by
  rw [h.upper,u.extract_eq,and_iff_right x.property]

def inner : P.N.parabolic →ₗ⁅ℂ⁆ R.N.parabolic :=
  restrictImage ((u.extract G).comp h.incl) _ fun x ↦ (h.image _).mp x.property

def innerPair : PairMap P.N.parabolicPair R.N.parabolicPair where
  coordinate := h.innerMap
  lie := h.inner
  compatibility D := by
    apply Subtype.ext
    change u.extract G (h.incl (P.N.parabolicPair.inclusion D)) = _
    have hx := DFunLike.congr_fun h.nested.1 D
    change h.incl (P.N.parabolicPair.inclusion D) = h.outerPair.inclusion D at hx
    rw [hx]
    exact (h.projectPair.compatibility D).trans
      (DFunLike.congr_fun R.N.parabolic_inclusion _).symm

def sectionPair : PairMap R.N.ambientPair h.outerPair where
  coordinate := h.subMap
  lie := u.place G
  compatibility D := by
    have he := congrArg (Within.subalgebra (Q := Q) (k := k)).incl (h.inclusion_diff D)
    exact he.trans (DFunLike.congr_fun h.sub_inclusion.1 _)

abbrev pull := h.sectionPair.restrict R.realized.connected
abbrev carry := h.innerPair.restrict P.realized.connected
abbrev base := h.projectPair.restrict P.realized.connected

theorem lower (Z : Representations.{0} R.N.parabolicPair) (Y : Representations.{0} h.outerPair)
    (f : Y.V →ₗ[ℂ] Z.V) (hf : IntertwinesRestriction h.incl LinearMap.id Y (h.carry.obj Z) f) :
    IntertwinesRestriction R.N.parabolic.incl LinearMap.id (h.pull.obj Y) Z f := by
  apply restricted ⟨R.N.parabolic_inclusion,R.N.parabolic_adjoint⟩ R.realized.connected
  intro x v
  let y : P.N.parabolic := ⟨(u.place G x.val).val, (h.image _).mpr (by
    rw [u.section_eq]
    exact x.property)⟩
  have hh : h.inner y = x := Subtype.ext (u.section_eq G x.val)
  have he := hf.1 y v
  change _ = Z.action (h.inner y) _ at he
  rw [hh] at he
  exact he

theorem kill (Z : Representations.{0} R.N.parabolicPair) (Y : Representations.{0} h.outerPair)
    (f : Y.V →ₗ[ℂ] Z.V) (hf : IntertwinesRestriction h.incl LinearMap.id Y (h.carry.obj Z) f) :
    relations Y (u.extract G) ≤ LinearMap.ker f := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,v,hx,rfl⟩
  let y : P.N.parabolic := ⟨x.val, (h.image x).mpr (hx.symm ▸ R.N.parabolic.zero_mem)⟩
  have hy : h.inner y = 0 := Subtype.ext hx
  have he := hf.1 y v
  change _ = Z.action (h.inner y) _ at he
  rw [hy,map_zero,LinearMap.zero_apply] at he
  exact he

theorem extend {Y : Representations.{0} h.outerPair} {X : Representations.{0} R.N.ambientPair}
    (F : Y.V →ₗ[ℂ] X.V) (hF : (h.pull.obj Y).Intertwines X F)
    (hz : relations Y (u.extract G) ≤ LinearMap.ker F) :
    Y.Intertwines (h.base.obj X) F := by
  apply (show ConnectedPair h.outerPair from P.realized.connected).intertwines
  intro x v
  have he := hz (generator Y (u.extract G) (x - u.place G (u.extract G x))
    (by rw [map_sub,u.section_eq,sub_self]) v)
  rw [LinearMap.mem_ker,map_sub,LinearMap.sub_apply,map_sub,sub_eq_zero] at he
  exact he.trans (hF.1 (u.extract G x) v)

/-- The radical of the outer parabolic and the unchanged Lie
summands belong to the kernel of the projection. Their action is
killed by evaluation, hence by the unique lift through coinduction. -/
theorem induced {Z : Representations.{0} R.N.parabolicPair}
    {X : Representations.{0} R.N.ambientPair} (hx : IsCoinduced R.N.parabolic.incl Z X) :
    IsCoinduced h.incl (h.carry.obj Z) (h.base.obj X) := by
  obtain ⟨e,he,hu⟩ := hx
  refine ⟨e,restricted h.nested P.realized.connected _ (fun x v ↦ he.1 (h.inner x) v),?_⟩
  intro Y f hf
  obtain ⟨F,⟨hF,hf'⟩,uniq⟩ := hu _ _ (h.lower Z Y f hf)
  have ht : relations Y (u.extract G) ≤ LinearMap.ker F := by
    refine separated (show ConnectedPair R.N.ambientPair from R.realized.connected) e hu F hF
      (relations Y (u.extract G)) (fun x ↦ invariant Y (u.extract G) (u.place G x)) ?_
    rw [hf']
    exact h.kill Z Y f hf
  refine ⟨F,⟨h.extend F hF ht,hf'⟩,?_⟩
  rintro L ⟨hL,hl⟩
  refine uniq L ⟨?_,hl⟩
  apply (show ConnectedPair R.N.ambientPair from R.realized.connected).intertwines
  intro x v
  have hy := hL.1 (u.place G x) v
  change _ = X.action (u.extract G (u.place G x)) _ at hy
  rw [u.section_eq] at hy
  exact hy

end Compatible
end Upq.Aq.Nest
end
