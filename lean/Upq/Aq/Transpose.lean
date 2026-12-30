import Upq.Aq.GramSigns
import Upq.ReverseReturn
import Upq.DualSigned

/-! # Transposition of the polynomial on compact multiplicities -/

noncomputable section
open ClassicalFPP LinearMap Finset
open scoped InnerProductSpace
namespace Upq.Aq
open Angular
variable {p q : ℕ} {A : Order q} {T : Rows} {C F : Coeff q} {L : Space q}
  {r : ℤ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}


theorem adjoint_compact {M : Space q} (hl : L.Rational) (hm : M.Rational)
    {f : M.V →ₗ[ℂ] L.V} (hf : f ∈ M.intertwiners L.E) :
    adjoint f ∈ L.intertwiners M.E :=
  fun ij x ↦ (hm.adjoint_equiv hl (f := f) (fun i j u ↦ (hf (i,j) u).symm) ij.1 ij.2 x).symm

theorem adjoint_cap (L : Space q) :
    adjoint L.cap = L.cup := by
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left,L.cup_inner]

theorem adjoint_out (L : Space q) (i : Fin q) (v : L.V) :
    adjoint L.bendOut (L.insertAt i v) =
      ∑ j, L.contragredient.contragredient.insertAt j
        (L.contragredient.insertAt i (L.insertAt j v)) := by
  apply ext_inner_left ℂ
  intro y
  rw [adjoint_inner_right,L.insert_inner,L.bendOut_apply,sum_inner,inner_sum]
  apply sum_congr rfl
  intro j _
  rw [Space.insert_inner,Space.insert_inner,Space.insert_inner,L.entry3_apply]

namespace Correspondence

theorem dual (U : Correspondence A C) (hl : L.Rational)
    {S : L.Bundle →ₗ[ℂ] C.V} {x} (hs : U.represents L.contragredient S x)
    (z : ℝ) :
    ∃ R, U.represents L.contragredient R (A.Q L z x) ∧
      ∀ i v, R (L.insertAt i v) = ∑ j, C.P (1-q-z) j i (S (L.insertAt j v)) := by
  have hm := hl.contragredient.contragredient
  have hb := U.natural hl.contragredient hm.defining _ _ hs
    L.contragredient.cap (fun ij x ↦ (L.contragredient.cap_eqv ij.1 ij.2 x).symm)
  rw [adjoint_cap] at hb
  have hd := U.poly hm hb (1-q-z)
  have hf : L.bendOut ∈ L.tripleDual.intertwiners L.contragredient.E :=
    fun ij v ↦ (L.bendOut_eqv ij.1 ij.2 v).symm
  have ht := U.natural hm.defining hl.contragredient _ _ hd
    (adjoint L.bendOut) (adjoint_compact hl.contragredient hm.defining hf)
  rw [adjoint_adjoint,← A.Q_as_bend hl (U.weight hs)] at ht
  refine ⟨_,ht,fun i v ↦ ?_⟩
  rw [comp_apply,adjoint_out L i v,map_sum]
  apply sum_congr rfl
  intro j _
  rw [Coeff.auxiliary_apply]
  have he (a : Fin q) :
      L.contragredient.cap (L.contragredient.contragredient.insertAt a
        (L.contragredient.insertAt i (L.insertAt j v))) =
      if i = a then L.insertAt j v else 0 := by
    rw [Space.cap_apply,sum_eq_single a]
    · rw [Space.insert_apply,if_pos rfl,Space.insert_apply]
    · intro k _ hk
      rw [Space.insert_apply,if_neg hk.symm,map_zero]
    · simp
  simp only [comp_apply,he]
  simp [apply_ite]

end Correspondence

end Upq.Aq
