import Upq.CompactExistence
import Upq.Aq.InducingLine
import Upq.Connected
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Highest weight modules from a defining representation -/

noncomputable section
open ClassicalFPP ClassicalFPP.Representations Finset
open scoped Classical TensorProduct
namespace Upq.Aq.Defining
open Angular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
variable {B g : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [R : P.Presentation] {n : ℕ}
variable (D : Representations.{0} P) [FiniteDimensional ℂ D.V]
  (d : D.V ≃ₗ[ℂ] (Fin n → ℂ)) (A : g → Matrix (Fin n) (Fin n) ℂ)

def Lifts (P : GKCoordinates B g) [P.Presentation] (L : Space n) : Prop :=
  ∃ (M : Representations.{0} P) (e : M.V ≃ₗ[ℂ] L.V),
    ∀ x v, e (M.action x v) = ∑ i, ∑ j, A x i j • L.E i j (e v)

variable {L N : Space n}
variable (hD : ∀ x v, d (D.action x v) = (A x).mulVec (d v))

omit [FiniteDimensional ℂ D.V] in
include hD in
theorem defining (hl : Lifts A P L) : Lifts A P L.defining := by
  obtain ⟨M,e,he⟩ := hl
  let b : (M.V ⊗[ℂ] D.V) ≃ₗ[ℂ] L.Bundle :=
    ((TensorProduct.congr e d).trans (TensorProduct.piScalarRight ℂ ℂ L.V (Fin n))).trans
      (WithLp.linearEquiv 2 ℂ (Fin n → L.V)).symm
  have hb (v w i) : L.component i (b (v ⊗ₜ[ℂ] w)) = d w i • e v := by
    simp only [b,LinearEquiv.trans_apply,TensorProduct.congr_tmul,
      TensorProduct.piScalarRight_apply,TensorProduct.piScalarRightHom_tmul]
    rfl
  refine ⟨tensorProduct M D R.separates,b,fun x v ↦ ?_⟩
  change M.V ⊗[ℂ] D.V at v
  change b ((tensorProduct M D R.separates).action x v) =
    ∑ i, ∑ j, A x i j • L.defining.E i j (b v)
  induction v using TensorProduct.induction_on with
  | zero => simp; exact map_zero ((tensorProduct M D R.separates).action x)
  | add v w hv hw => simp only [map_add,hv,hw,smul_add,sum_add_distrib]
  | tmul v w =>
    rw [tensorProduct_action_tmul,map_add]
    apply L.bundle_ext
    intro k
    simp only [map_add,hb,hD,he,map_sum,map_smul,L.defining_apply,
      smul_add,sum_add_distrib,smul_ite,smul_zero]
    simp [Matrix.mulVec,dotProduct,Finset.smul_sum,sum_smul,smul_smul,mul_comm]

theorem submodule (hc : ConnectedPair P) (hl : Lifts A P L) (f : N.Embedding L) :
    Lifts A P N := by
  obtain ⟨M,e,he⟩ := hl
  let a := e.symm.toLinearMap.comp f.f
  have hin : Function.Injective a :=
    e.symm.injective.comp (f.f.isometryOfInner f.isometry).injective
  have ha (x) (v : N.V) : M.action x (a v) = a (∑ i, ∑ j, A x i j • N.E i j v) := by
    apply e.injective
    simp only [he,a,LinearMap.comp_apply,LinearEquiv.coe_coe,e.apply_symm_apply,
      f.equiv,map_sum,map_smul]
  let S := hc.stable M a.range (by rintro x _ ⟨v,rfl⟩; exact ⟨_,(ha x v).symm⟩)
  let b := LinearEquiv.ofInjective a hin
  refine ⟨S.asGK,b.symm,fun x v ↦ ?_⟩
  obtain ⟨w,rfl⟩ := b.surjective v
  change b.symm (S.asGK.action x (b w)) = ∑ i, ∑ j, A x i j • N.E i j (b.symm (b w))
  rw [b.symm_apply_apply,b.symm_apply_eq]
  exact Subtype.ext (ha _ _)

include hD in
theorem det (r : ℤ) (hl : Lifts A P L) : Lifts A P (L.twist r) := by
  obtain ⟨M,e,he⟩ := hl
  have ht (x) : LinearMap.trace ℂ D.V (D.action x) = (A x).trace := by
    have h : d.conj (D.action x) = (A x).mulVecLin := by
      apply LinearMap.ext; intro v
      change d (D.action x (d.symm v)) = _
      rw [hD,d.apply_symm_apply]
      rfl
    rw [← LinearMap.trace_conj' _ d,h,LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ _)]
    exact congrArg Matrix.trace (Matrix.toLin'.symm_apply_apply (A x))
  refine ⟨pairCharacterTwist (DetPower.character D r) M,e,fun x v ↦ ?_⟩
  change M.V at v
  change e ((pairCharacterTwist (DetPower.character D r) M).action x v) =
    ∑ i, ∑ j, A x i j • (L.twist r).E i j (e v)
  rw [pairCharacterTwist_action,map_add,he,map_smul,DetPower.differential,ht]
  have h (i j) : (L.twist r).E i j (e v) =
      L.E i j (e v) + (if i = j then (r:ℂ) else 0) • e v := rfl
  rw [Matrix.trace,mul_sum,sum_smul,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [h,smul_add,sum_add_distrib]
  rw [sum_eq_single_of_mem i (mem_univ _) (f := fun j ↦ A x i j •
    (if i = j then (r:ℂ) else 0) • e v)]
  · rw [if_pos rfl,smul_smul,mul_comm,Matrix.diag_apply]
  · intro j _ hj
    rw [if_neg hj.symm,zero_smul,smul_zero]

include hD in
theorem lift (hc : ConnectedPair P) {μ : Weight n} (h : Antitone μ) :
    ∃ L : Space n, L.Simple μ ∧ Lifts A P L := by
  refine Space.simple_with _ ?_ (fun hl f ↦ submodule A hc (defining D d A hD hl) f)
    (det D d A hD) h
  let χ := DetPower.character D 0
  refine ⟨χ.line,LinearEquiv.refl ℂ ℂ,fun x v ↦ ?_⟩
  rw [χ.line_action,DetPower.differential]
  change (((0:ℤ):ℂ) * LinearMap.trace ℂ D.V (D.action x)) • (v:ℂ) = ∑ i, ∑ j, A x i j • (0:ℂ)
  simp

end Upq.Aq.Defining
end
