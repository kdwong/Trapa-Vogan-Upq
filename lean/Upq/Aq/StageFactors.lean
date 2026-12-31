import Upq.Aq.StageTangents

/-! # The two compact inclusions of a distinguished block -/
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

namespace Within
variable (u) (G)

theorem projection_diff (D : AlgebraicGroupLieAlgebra ℂ Q.B) :
    u.select G ((stagePair Q k).inclusion D) =
      G.pair.inclusion (coordinateTangentMap (u.coord G Q.realized) D) := by
  refine Eq.trans ?_ (u.compatible G Q.realized D)
  apply G.coords.lie.toLinearEquiv.injective
  change G.coords.lie _ = G.coords.lie _
  rw [select_matrix,ambient_incl,matrix_lieMap]
  have he : H.coords.lie (Q.N.ambientPair.inclusion D) =
      H.coords.lie (Q.realized.levi.inclusion D).val := by
    rw [← Q.tangent_inclusion]
    exact congrArg H.coords.lie (DFunLike.congr_fun Q.levi_inclusion D).symm
  rw [he]

abbrev includeCompact := ColumnEmbedding.embedding u Q.realized G

theorem inclusion_diff (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] G.A₀)) :
    u.includeBlock G (G.pair.inclusion D) =
      (stagePair Q k).inclusion (coordinateTangentMap (u.includeCompact G) D) := by
  apply Subtype.ext
  apply Subtype.ext
  apply H.coords.lie.toLinearEquiv.injective
  change H.coords.lie (u.embed G (G.pair.inclusion D)) = H.coords.lie _
  rw [embed_matrix,ambient_incl]
  ext i j
  have t := tangent_matrix Q (coordinateTangentMap (u.includeCompact G) D) i j
  change H.coords.lie ((Q.N.parabolic.incl.comp Q.N.parabolicPair.inclusion) _) i j = _ at t
  rw [Q.N.parabolic_inclusion,coordinateTangentMap_functional] at t
  rw [t]
  change _ = tangentFunctional _ D
    (ColumnEmbedding.embedding u Q.realized G (Q.realized.restrict (H.coords.compactCoordinateMatrix i j)))
  rw [ColumnEmbedding.restrict_entry]
  by_cases hi : i ∈ Set.range u.idx
  · obtain ⟨a,rfl⟩ := hi
    by_cases hj : j ∈ Set.range u.idx
    · obtain ⟨b,rfl⟩ := hj
      rw [Corner.entry,GroupMatrix.inside,MatrixPair.tangent]
    rw [Corner.absent _ _ _ _ (.inr hj),GroupMatrix.cross _ _ _ _ hj,map_zero]
  rw [Corner.absent _ _ _ _ (.inl hi),GroupMatrix.outside _ _ _ _ hi]
  split
  · change 0 = Coalgebra.counit (R := ℂ) (D.val 1)
    rw [D.val.map_one_eq_zero,map_zero]
  rw [map_zero]

def large : Factor (stagePair Q k) G.pair where
  big := Q.realized.connected
  small := CompactProduct.connectedPair G
  proj := ⟨u.coord G Q.realized,u.select G,u.projection_diff G⟩
  incl := ⟨u.includeCompact G,u.includeBlock G,u.inclusion_diff G⟩
  split := u.select_section G
  bracket := u.bracket G
  compact x := by
    obtain ⟨D,he⟩ := u.rest_tangent G x
    exact ⟨D,Subtype.ext (Subtype.ext ((ambient_incl D).trans he))⟩

end Within

namespace Compatible
open Within
variable (h : Compatible P Q R u)

include h in
theorem different (i j : Fin (p+q)) (hne : P.layout.block (u.idx i) ≠ P.layout.block (u.idx j)) :
    R.layout.block i ≠ R.layout.block j := by
  have hl (a b : Fin (p+q)) (ha : P.layout.block (u.idx a) < P.layout.block (u.idx b)) :
      R.layout.block a < R.layout.block b := by
    rcases (h.roots _ _).mp ha with he|⟨c,d,hc,hd,hcd⟩
    · simp [u.member] at he
    rwa [u.idx.injective hc,u.idx.injective hd] at hcd
  exact hne.lt_or_gt.elim (fun e ↦ (hl i j e).ne) (fun e ↦ (hl j i e).ne.symm)

def subMap : P.B →ₐc[ℂ] R.B :=
  (P.realized.descend ((R.N.compact.coordinate.comp (u.includeCompact G)).comp Q.N.compact.coordinate)
    (by
      intro i j hne
      change R.N.compact.coordinate
        (ColumnEmbedding.embedding u Q.realized G (Q.realized.restrict _)) = _
      rw [ColumnEmbedding.restrict_entry]
      by_cases hi : i ∈ Set.range u.idx
      · obtain ⟨a,rfl⟩ := hi
        by_cases hj : j ∈ Set.range u.idx
        · obtain ⟨b,rfl⟩ := hj
          rw [GroupMatrix.inside]
          exact R.realized.off a b (h.different _ _ hne)
        rw [GroupMatrix.cross _ _ _ _ hj,map_zero]
      rw [GroupMatrix.outside _ _ _ _ hi,if_neg (fun he ↦ hne (congrArg P.layout.block he)),map_zero])).val

theorem sub_entry (x : Q.B) :
    h.subMap (h.outerMap x) = R.N.compact.coordinate (u.includeCompact G x) := by
  obtain ⟨z,rfl⟩ := Q.onto x
  rw [h.outer_entry]
  unfold subMap
  exact (P.realized.descend _ _).property _

theorem projection_diff (D : AlgebraicGroupLieAlgebra ℂ P.B) :
    u.select G (h.fine.inclusion D) =
      R.N.ambientPair.inclusion (coordinateTangentMap h.innerMap D) := by
  apply G.coords.lie.toLinearEquiv.injective
  change G.coords.lie _ = G.coords.lie _
  rw [select_matrix,h.fine_incl]
  ext i j
  have t := tangent_matrix R (coordinateTangentMap h.innerMap D) i j
  change G.coords.lie ((R.N.parabolic.incl.comp R.N.parabolicPair.inclusion) _) i j = _ at t
  rw [R.N.parabolic_inclusion,coordinateTangentMap_functional] at t
  rw [t,Matrix.submatrix_apply]
  change _ = tangentFunctional _ D (h.innerMap _)
  rw [h.inner_entry]
  have e := tangent_matrix P D (u.idx i) (u.idx j)
  change H.coords.lie ((P.N.parabolic.incl.comp P.N.parabolicPair.inclusion) D) _ _ = _ at e
  rwa [P.N.parabolic_inclusion] at e

theorem inclusion_diff (D : AlgebraicGroupLieAlgebra ℂ R.B) :
    u.includeBlock G (R.N.ambientPair.inclusion D) =
      h.fine.inclusion (coordinateTangentMap h.subMap D) := by
  rw [R.N.compact.inclusion_eq,LieHom.comp_apply,u.inclusion_diff]
  apply congrArg (stagePair Q k).inclusion
  apply tangentFunctional_injective
  conv => rhs; change tangentFunctional Q.B (coordinateTangentMap h.outerMap (coordinateTangentMap h.subMap D))
  rw [coordinateTangentMap_functional,← R.N.compact.tangent_eq,
    coordinateTangentMap_functional,coordinateTangentMap_functional]
  ext x
  exact congrArg (tangentFunctional R.B D) (h.sub_entry x).symm

def small : Factor h.fine R.N.ambientPair where
  big := P.realized.connected
  small := R.realized.connected
  proj := ⟨h.innerMap,u.select G,h.projection_diff⟩
  incl := ⟨h.subMap,u.includeBlock G,h.inclusion_diff⟩
  split := u.select_section G
  bracket := u.bracket G
  compact x := by
    obtain ⟨D,he⟩ := h.exterior x
    exact ⟨D,Subtype.ext (Subtype.ext ((h.fine_incl D).trans he))⟩

end Compatible
end Upq.Aq.Nest
end
