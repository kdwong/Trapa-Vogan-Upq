import Upq.Aq.StageRestriction

/-! # Compact Lie algebras in a refinement -/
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

/-- The tangent image of the compact Levi is the intersection of
the Levi algebra with the compact algebra. -/
theorem tangent_image (Q : Parabolic H B) (x : H.g) :
    (∃ D, Q.N.ambientPair.inclusion D = x) ↔
    x ∈ Q.levi ∧ Rows.splits (p := r) (q := s) (H.coords.lie x) := by
  constructor
  · rintro ⟨D,rfl⟩
    refine ⟨?_,(Rows.compact_iff H _).mp ?_⟩
    · rw [← Q.levi_inclusion]
      exact (Q.pair.inclusion D).property
    rw [Q.N.compact.inclusion_eq]
    exact ⟨_,rfl⟩
  rintro ⟨h₁,h₂⟩
  let y : Rows.compactLie H := ⟨x,(Rows.compact_iff H _).mpr h₂⟩
  exact (Q.N.stage.mem_compactLeviImage y).mp ((Q.mem_compactLevi y).mpr h₁)

namespace Within
local notation "U" => subalgebra (Q := Q) (k := k)

theorem compact_in (Q : Parabolic H B) (k : Fin B.length)
    (D : AlgebraicGroupLieAlgebra ℂ Q.B) :
    Q.N.parabolicPair.inclusion D ∈ subalgebra (Q := Q) (k := k) := by
  have ht := (tangent_image Q _).mp ⟨D,rfl⟩
  apply ofRow
  · change (Q.N.parabolic.incl.comp Q.N.parabolicPair.inclusion) D ∈ _
    rw [Q.N.parabolic_inclusion]
    exact ht.1
  change Rows.splits (p := r) (q := s)
    (H.coords.lie ((Q.N.parabolic.incl.comp Q.N.parabolicPair.inclusion) D))
  rw [Q.N.parabolic_inclusion]
  exact ht.2

theorem stable (Q : Parabolic H B) (k : Fin B.length) :
    StableLie Q.N.parabolicPair (subalgebra (Q := Q) (k := k)) := by
  obtain ⟨T,⟨Z⟩,hi⟩ := CompactFactor.connected_subpair Q.N.parabolicPair _
    Q.leviPresentation.separates Q.realized.connected (compact_in Q k)
  let := finiteTangent T
  have e := LieHom.ext (f := (subalgebra (Q := Q) (k := k)).incl.comp T.inclusion)
    (g := Q.N.parabolicPair.inclusion) hi
  exact StableLie.of_inclusion T ⟨e,GKCoordinates.inclusion_adjoint T Q.N.parabolicPair
    Q.realized.connected _ e⟩

abbrev stagePair (Q : Parabolic H B) (k : Fin B.length) := (stable Q k).pair

theorem ambient_incl (D : AlgebraicGroupLieAlgebra ℂ Q.B) :
    ((stagePair Q k).inclusion D).val.val = Q.N.ambientPair.inclusion D :=
  (congrArg Q.N.parabolic.incl (DFunLike.congr_fun (stable Q k).inclusion.1 D)).trans
    (DFunLike.congr_fun Q.N.parabolic_inclusion D)

variable (u) (G)
def select : (U) →ₗ⁅ℂ⁆ G.g := (u.extract G).comp (U).incl

theorem select_matrix (x : U) : G.coords.lie (u.select G x) =
    (H.coords.lie x.val.val).submatrix u.idx u.idx := by
  rw [select,LieHom.comp_apply,u.extract_eq,corner_matrix]
  rfl

theorem select_section (x : G.g) : u.select G (u.includeBlock G x) = x :=
  u.section_eq G x

def rest (x : U) := x - u.includeBlock G (u.select G x)

theorem rest_zero (x : U) : u.corner G H (u.rest G x).val.val = 0 := by
  rw [← u.extract_eq]
  change u.select G (u.rest G x) = _
  rw [rest,map_sub,select_section,sub_self]

theorem rest_tangent (x : U) : ∃ D, Q.N.ambientPair.inclusion D = (u.rest G x).val.val := by
  apply (tangent_image Q _).mpr
  refine ⟨diagonal_mem _,?_⟩
  intro i j hij
  by_cases hi : i ∈ Set.range u.idx
  · obtain ⟨a,rfl⟩ := hi
    by_cases hj : j ∈ Set.range u.idx
    · obtain ⟨b,rfl⟩ := hj
      have e := u.corner_matrix G H (u.rest G x).val.val
      rw [rest_zero,map_zero] at e
      exact congrFun (congrFun e.symm a) b
    exact (Q.levi_entries _).mp (diagonal_mem _) _ _ (u.off a j hj)
  exact (u.rest G x).property _ _ (outer (Q := Q) i j (mt (u.range i).mpr hi) hij)

end Within

namespace Compatible
open Within
variable (h : Compatible P Q R u)

abbrev fine := compactPullback (stagePair Q k) h.outerMap
instance finePresentation : h.fine.Presentation :=
  closedPresentation (stagePair Q k) P.leviPresentation h.outerMap h.onto

def onSub : (stagePair Q k).CompactRestriction h.fine := compactPullbackMap _ _

theorem sub_inclusion : PairLieInclusion h.fine h.outerPair (subalgebra (Q := Q) (k := k)).incl :=
  restrict_inclusion (compactPullback_restrict _ _) (compactPullback_restrict _ _) (stable Q k).inclusion

theorem fine_incl (D : AlgebraicGroupLieAlgebra ℂ P.B) :
    (h.fine.inclusion D).val.val = P.N.ambientPair.inclusion D :=
  (ambient_incl (Q := Q) (k := k) (coordinateTangentMap h.outerMap D)).trans (h.tangent_eq D)

include h in
theorem exterior (x : subalgebra (Q := Q) (k := k)) :
    ∃ D, P.N.ambientPair.inclusion D = (u.rest G x).val.val := by
  obtain ⟨D,hD⟩ := u.rest_tangent G x
  have ht := (tangent_image Q _).mp ⟨D,hD⟩
  refine (tangent_image P _).mpr ⟨(h.diagonal _).mpr ⟨ht.1,?_⟩,ht.2⟩
  rw [rest_zero]
  exact R.levi.zero_mem

end Compatible
end Upq.Aq.Nest
end
