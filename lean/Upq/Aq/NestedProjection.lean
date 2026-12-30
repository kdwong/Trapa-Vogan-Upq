import Upq.Aq.StageLayouts
import Upq.Aq.BlockRho
import Upq.Aq.InsertModule
import Upq.Aq.UpperMultiplicity

/-! # Roots, weights and projections in a nested pair of parabolics -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule CategoryTheory
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q r s : ℕ} {A B I J U V : Columns} {G : UnitaryPair p q} {H : UnitaryPair r s}
namespace Nest
open Finset Rows

namespace Segment
variable (T : Segment p q)
namespace Agrees
variable {T} {O : Layout T.coarse r s} {u : Within O T.mid p q}
  {F : Layout T.fine r s} {L : Layout T.inner p q}
  (h : Agrees u F.block L.block)
include h

theorem inside_eq (a b) :
    F.block (u.idx a) = F.block (u.idx b) ↔ L.block a = L.block b := by
  rw [h.expanded,h.expanded,T.inj.eq_iff]

theorem inside_lt (a b) :
    F.block (u.idx a) < F.block (u.idx b) ↔ L.block a < L.block b := by
  rw [h.expanded,h.expanded]
  simp only [Fin.lt_def,inc,add_lt_add_iff_left]

theorem outside_eq {i j} (hi : i ∉ Set.range u.idx ∨ j ∉ Set.range u.idx) :
    F.block i = F.block j ↔ O.block i = O.block j := by
  rw [← h.contracted,← h.contracted]
  refine ⟨congrArg _,fun he ↦ (T.same he).resolve_right fun hm ↦ ?_⟩
  exact hi.elim (fun hn ↦ hn ((h.middle i).mpr hm))
    (fun hn ↦ hn ((h.middle j).mpr (he.symm.trans hm)))

theorem coarse_le {i j} (hij : F.block i ≤ F.block j) :
    O.block i ≤ O.block j := by
  rw [← h.contracted,← h.contracted]
  exact T.mono hij

theorem coarse_lt {i j} (hij : O.block i < O.block j) :
    F.block i < F.block j :=
  lt_of_not_ge fun he ↦ hij.not_ge (h.coarse_le he)

theorem outside_lt {i j} (hi : i ∉ Set.range u.idx ∨ j ∉ Set.range u.idx) :
    F.block i < F.block j ↔ O.block i < O.block j := by
  exact ⟨fun he ↦ (h.coarse_le he.le).lt_of_ne (mt (h.outside_eq hi).mpr he.ne),
    fun he ↦ h.coarse_lt he⟩

theorem roots (i j) :
    F.block i < F.block j ↔ O.block i < O.block j ∨
      ∃ a b, u.idx a = i ∧ u.idx b = j ∧ L.block a < L.block b := by
  constructor
  · intro hij
    by_cases he : i ∈ Set.range u.idx ∧ j ∈ Set.range u.idx
    · obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := he
      exact Or.inr ⟨a,b,rfl,rfl,(h.inside_lt a b).mp hij⟩
    exact Or.inl ((h.outside_lt (not_and_or.mp he)).mp hij)
  rintro (he|⟨a,b,rfl,rfl,he⟩)
  · exact h.coarse_lt he
  exact (h.inside_lt a b).mpr he

theorem line (x : UnitaryMatrixLie r s) :
    F.traces x = O.traces x + L.traces (x.submatrix u.idx u.idx) := by
  rw [Layout.traces,Layout.traces,Layout.traces,← sub_eq_iff_eq_add',← sum_sub_distrib]
  symm
  refine Fintype.sum_of_injective _ u.idx.injective _ _ ?_ ?_
  · intro i hi
    have hn := mt (h.middle i).mpr hi
    have he := (T.outer_iff (F.block i) hn).mp rfl
    have hx : exponent T.fine (F.block i) = exponent T.coarse (O.block i) := by
      rw [← h.contracted]
      exact (congrArg _ he).trans (T.outside_exp _ hn)
    rw [hx,sub_self]
  intro a
  rw [h.expanded,T.inside_exp,u.member,T.mid_exp,Int.cast_zero,zero_mul,sub_zero]
  rfl

/-! ## Decomposition of the trace on the nilradical -/

theorem roots_sum (z : Slots r s → ℂ) :
    (∑ i, ∑ j, if F.block i < F.block j then z i - z j else 0) =
    (∑ i, ∑ j, if O.block i < O.block j then z i - z j else 0) +
    (∑ a, ∑ b, if L.block a < L.block b then z (u.idx a) - z (u.idx b) else 0) := by
  rw [← sub_eq_iff_eq_add',← sum_sub_distrib]
  symm
  refine Fintype.sum_of_injective _ u.idx.injective _ _ ?_ ?_
  · intro i hi
    simp only [h.outside_lt (Or.inl hi),sub_self]
  intro a
  rw [← sum_sub_distrib]
  refine Fintype.sum_of_injective _ u.idx.injective _ _ ?_ ?_
  · intro j hj
    simp only [h.outside_lt (Or.inr hj),sub_self]
  intro b
  simp only [h.inside_lt,u.member,lt_self_iff_false,if_false,sub_zero]

theorem normalizing (z : Slots r s → ℂ) :
    (∑ i, (detWeight T.fine (F.block i) : ℂ) * z i) =
    (∑ i, (detWeight T.coarse (O.block i) : ℂ) * z i) +
    (∑ i, (detWeight T.inner (L.block i) : ℂ) * z (u.idx i)) := by
  rw [← F.root_sum,← O.root_sum,← L.root_sum (fun i ↦ z (u.idx i))]
  exact h.roots_sum z

end Agrees
end Segment

/-! ## The compact quotients in a refinement -/

theorem factors_through {D : Type} [CommRing D] [HopfAlgebra ℂ D]
    (P : Parabolic G J) (g : (ℂ ⊗[ℝ] G.A₀) →ₐc[ℂ] D)
    (h : ∀ i j, P.layout.block i ≠ P.layout.block j →
      g (G.coords.compactCoordinateMatrix i j) = 0) :
    ∃ f : P.B →ₐc[ℂ] D, ∀ a, f (P.N.compact.coordinate a) = g a := by
  exact ⟨(P.realized.descend g h).val,(P.realized.descend g h).property⟩

namespace Segment.Agrees
variable {T : Segment p q} {P : Parabolic H T.fine} {Q : Parabolic H T.coarse}
  {R : Parabolic G T.inner} {u : Within Q.layout T.mid p q}
  (h : Agrees u P.layout.block R.layout.block)
include h


theorem compact :
    ∃ (f : Q.B →ₐc[ℂ] P.B) (g : R.B →ₐc[ℂ] P.B),
      (∀ a, f (Q.N.compact.coordinate a) = P.N.compact.coordinate a) ∧
      (∀ i j, g (R.N.compact.coordinate (G.coords.compactCoordinateMatrix i j)) =
        P.N.compact.coordinate (H.coords.compactCoordinateMatrix (u.idx i) (u.idx j))) := by
  obtain ⟨f,hf⟩ := factors_through Q P.N.compact.coordinate (by
    intro i j he
    apply P.realized.off
    intro hij
    apply he
    rw [← h.contracted,← h.contracted,hij])
  let a := u.coord G Q.realized
  have hm (i j) : (f.comp a) (G.coords.compactCoordinateMatrix i j) =
      P.N.compact.coordinate (H.coords.compactCoordinateMatrix (u.idx i) (u.idx j)) := by
    exact (congrArg f (u.coord_entry G Q.realized i j)).trans (hf _)
  obtain ⟨g,hg⟩ := factors_through R (f.comp a) (by
    intro i j he
    rw [hm]
    exact P.realized.off _ _ (mt (h.inside_eq _ _).mp he))
  exact ⟨f,g,hf,fun _ _ ↦ (hg _).trans (hm _ _)⟩

end Segment.Agrees

/-! ## The Lie subalgebras and the actual projections -/

namespace Within
variable {d : Layout J r s} {k : Fin J.length} (u : Within d k p q)
  (G : UnitaryPair p q) (H : UnitaryPair r s)

def corner (x : H.g) : G.g := G.coords.lie.symm ((H.coords.lie x).submatrix u.idx u.idx)

theorem corner_matrix (x : H.g) :
    G.coords.lie (u.corner G H x) = (H.coords.lie x).submatrix u.idx u.idx :=
  G.coords.lie.apply_symm_apply _

end Within

namespace Segment.Agrees
variable {T : Segment p q} {P : Parabolic H T.fine} {Q : Parabolic H T.coarse}
  {R : Parabolic G T.inner} {u : Within Q.layout T.mid p q}
  (h : Agrees u P.layout.block R.layout.block)
include h


theorem upper (x : H.g) :
    x ∈ P.N.parabolic ↔ x ∈ Q.N.parabolic ∧ u.corner G H x ∈ R.N.parabolic := by
  rw [P.parabolic_entries,Q.parabolic_entries,R.parabolic_entries,u.corner_matrix]
  constructor
  · intro hx
    exact ⟨fun i j hij ↦ hx _ _ (h.coarse_lt hij),
      fun a b hab ↦ hx _ _ ((h.inside_lt _ _).mpr hab)⟩
  rintro ⟨hQ,hR⟩ i j hij
  rcases (h.roots _ _).mp hij with e|⟨a,b,rfl,rfl,hab⟩
  · exact hQ _ _ e
  exact hR _ _ hab

theorem diagonal (x : H.g) :
    x ∈ P.levi ↔ x ∈ Q.levi ∧ u.corner G H x ∈ R.levi := by
  rw [P.levi_entries,Q.levi_entries,R.levi_entries,u.corner_matrix]
  constructor
  · intro hx
    exact ⟨fun i j hij ↦ hx _ _ (fun e ↦ hij (by
        rw [← h.contracted,← h.contracted,e])),
      fun a b hab ↦ hx _ _ (mt (h.inside_eq _ _).mp hab)⟩
  rintro ⟨hQ,hR⟩ i j hij
  by_cases he : i ∈ Set.range u.idx ∧ j ∈ Set.range u.idx
  · obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := he
    exact hR _ _ (mt (h.inside_eq _ _).mpr hij)
  exact hQ _ _ (mt (h.outside_eq (not_and_or.mp he)).mpr hij)

theorem projection (x : P.N.parabolic) :
    u.corner G H (P.N.projection x).val =
      (R.N.projection ⟨u.corner G H x.val,((h.upper _).mp x.property).2⟩).val := by
  apply G.coords.lie.toLinearEquiv.injective
  change G.coords.lie (u.corner G H _) = G.coords.lie (R.N.projection _).val
  ext a b
  rw [u.corner_matrix,Matrix.submatrix_apply,P.projection_entries,R.projection_entries]
  simp only [h.inside_eq,u.corner_matrix,Matrix.submatrix_apply]

theorem unaltered (x : P.N.parabolic) (i j)
    (hij : i ∉ Set.range u.idx ∨ j ∉ Set.range u.idx) :
    H.coords.lie (P.N.projection x).val i j =
      H.coords.lie (Q.N.projection ⟨x.val,((h.upper _).mp x.property).1⟩).val i j := by
  simp only [P.projection_entries,Q.projection_entries,h.outside_eq hij]

theorem determinant (x : P.N.parabolic) :
    P.N.determinant.differential x =
      Q.N.determinant.differential ⟨x.val,((h.upper _).mp x.property).1⟩ +
      R.N.determinant.differential ⟨u.corner G H x.val,((h.upper _).mp x.property).2⟩ := by
  rw [P.determinant,Q.determinant,R.determinant]
  simp only [u.corner_matrix,Matrix.submatrix_apply]
  exact h.normalizing (fun i ↦ H.coords.lie x.val i i)

end Segment.Agrees

end Nest
end Upq.Aq

end
