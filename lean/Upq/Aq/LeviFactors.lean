import Upq.Aq.InducingContents

/-! # Restriction of the inducing representation to the individual Levi factors -/

noncomputable section
open ClassicalFPP CategoryTheory Finset
open scoped Classical
namespace Upq.Aq
variable {p q r s m n : ℕ} {G : UnitaryPair p q} {H : UnitaryPair r s}
  {X : Representations.{0} G.pair} {M : ℤ} {L : Multiset ℤ} {A B D U W : Blocks}

attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Blocks

/-- Restriction to one unitary factor. The matrix units act through
the indicated embedding. The complexified compact groups are connected. -/
def Contains {J : Columns} (P : Parabolic H J) (Z : Representations.{0} P.pair)
    (k : Fin J.length) {a b : ℕ} (K : UnitaryPair a b) (T : Representations.{0} K.pair) : Prop :=
  ∃ (u : Nest.Within P.layout k a b) (f : T.V →ₗ[ℂ] Z.V),
    J[k].r = a ∧ J[k].s = b ∧ Function.Injective f ∧ ∀ i j v,
      Z.action (P.unitAt ((u.member i).trans (u.member j).symm)) (f v) =
        f (T.action (K.coords.generatorUnit i j) v)

def Factor {J : Columns} (P : Parabolic H J) (Z : Representations.{0} P.pair)
    (k : Fin J.length) (B : Blocks) : Prop :=
  ∃ (a b : ℕ) (K : UnitaryPair a b) (T : Representations.{0} K.pair),
    T.IsHarishChandra ∧ T.IsIrreducible ∧ B.Labels K T ∧ Contains P Z k K T

end Blocks

open Blocks

namespace Relative.ProductCoordinates
variable {hn : 0 < p+q} {ha : 0 < 0+m}
  {P : Parabolic H (frame p q 0 m M hn ha)} {Z : Representations.{0} P.pair}
  (C : ProductCoordinates X Z)

private theorem trace_unit {i j : Fin (r+s)} (h : P.layout.block i = P.layout.block j) :
    P.layout.traces (H.coords.lie (P.unitAt h).val) =
      if i = j then (exponent _ (P.layout.block i) : ℂ) else 0 := by
  rw [P.matrix_unit,Layout.traces,sum_eq_single_of_mem i (mem_univ _)]
  · by_cases hij : i = j <;> simp [hij,eq_comm]
  intro k _ hk
  simp [Ne.symm hk]

include C

theorem middle_factor (hc : X.IsHarishChandra) (hi : X.IsIrreducible)
    (hd : D.Labels G X) : Factor P Z (Middle.mid M hn ha) D := by
  refine ⟨p,q,G,X,hc,hi,hd,C.s,C.f.toLinearMap,rfl,rfl,C.f.injective,?_⟩
  intro i j v
  change Z.action _ (C.f v) = C.f _
  rw [C.action,trace_unit,C.s.member,show exponent _ (Middle.mid M hn ha) = 0 from
    (frame_exponents M hn ha).2.1,Int.cast_zero,ite_self,zero_smul,add_zero,P.matrix_unit]
  congr 3
  apply G.coords.lie.toLinearEquiv.injective
  change G.coords.lie (G.coords.lie.symm _) = G.coords.lie (G.coords.generatorUnit i j)
  rw [G.coords.lie.apply_symm_apply,G.coords.lie_generatorUnit]
  ext a b
  simp only [Matrix.submatrix_apply,Matrix.single_apply,C.s.idx.injective.eq_iff]

theorem outer_factor {K : UnitaryPair 0 m} {k : Fin (frame p q 0 m M hn ha).length}
    (hr : (frame p q 0 m M hn ha)[k].r = 0) (hs : (frame p q 0 m M hn ha)[k].s = m)
    (hk : k ≠ Middle.mid M hn ha) {t : ℤ} (ht : exponent _ k = t)
    (hc : (DetPower.line K t).IsHarishChandra)
    (hd : A.Labels K (DetPower.line K t)) (hi : X.IsIrreducible) :
    Factor P Z k A := by
  obtain ⟨u⟩ := Nest.within_exists P.layout k hr hs
  let := hi.1
  obtain ⟨x,hx⟩ := exists_ne (0 : X.V)
  let f : (DetPower.line K t).V →ₗ[ℂ] Z.V :=
    C.f.toLinearMap.comp (LinearMap.toSpanSingleton ℂ X.V x)
  refine ⟨0,m,K,DetPower.line K t,hc,DetPower.line_irreducible K t,hd,u,f,hr,hs,?_,?_⟩
  · exact C.f.injective.comp (show Function.Injective (LinearMap.toSpanSingleton ℂ X.V x)
      from fun a b h ↦ (smul_left_injective ℂ hx) h)
  intro i j v
  have hsub : (Matrix.single (u.idx i) (u.idx j) (1:ℂ)).submatrix C.s.idx C.s.idx = 0 := by
    ext a b
    have ne : u.idx i ≠ C.s.idx a := fun e ↦
      hk ((u.member i).symm.trans ((congrArg P.layout.block e).trans (C.s.member a)))
    simp [ne]
  rw [DetPower.line_action,K.coords.lie_generatorUnit,map_smul]
  change Z.action _ (C.f _) = _ • C.f _
  rw [C.action,trace_unit,u.member,ht,P.matrix_unit,hsub,map_zero,map_zero,
    LinearMap.zero_apply,map_zero,zero_add]
  rw [Matrix.trace,sum_eq_single_of_mem i (mem_univ _)]
  · by_cases hij : i = j <;> simp [hij]
  intro a _ he
  simp [Ne.symm he]

end Relative.ProductCoordinates

end Upq.Aq

end
