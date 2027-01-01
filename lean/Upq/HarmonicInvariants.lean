import Upq.TensorRecovery
import Upq.CompactCoefficient
import Upq.OscillatorReciprocity
import Upq.OscillatorAdjoint

/-! # Compact invariants and intertwiners on harmonics -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}
open PolynomialSpace
open Upq.Compact Submodule
namespace Stage
variable (F : Stage S r s)
variable {F} (A : F.Actions)

namespace Actions

/-- The positive Fock form and the two commuting compact actions on
polynomials. The degree is preserved by both maximal compact groups. -/
structure Unitary : Prop where
  positive : (F.E.ω 1).Positive
  rational : Rational A.U
  adjoint : Adjoint A.U (F.E.ω 1)
  commute : ∀ i j, sign i = sign j → Intertwines F.E.poly.E F.E.poly.E (A.U i j)

theorem unitary (hp : (F.E.ω 1).Positive) : A.Unitary :=
  ⟨hp,A.rational,A.adjoint,fun i j _ ↦ A.commute hp i j⟩

variable {A} (h : A.Unitary)
namespace Unitary

include h
theorem first_stable (η : Dominant r s) : Stable A.U (F.E.poly.initial η) :=
  fun i j hij u hu ↦ ⟨A.stable _ i j hij u hu.1,(h.commute i j hij).map_highest hu.2⟩

theorem contract_action (i j : Index D.p D.q) (hij : sign i = sign j)
    (z : F.J.B.V) (u : F.E.Y) :
    F.E.contraction (F.sourceAction j i z) u =
      F.E.contraction z (A.U i j u) - D.unitAction i j (F.E.contraction z u) := by
  induction z using F.E.induction with
  | hp v x =>
    rw [A.pure_action j i hij.symm,map_sub,LinearMap.sub_apply,F.E.contraction_pure,
      F.E.contraction_pure,F.E.contraction_pure,F.E.contraction_pure,
      h.adjoint j i hij.symm,map_smul]
  | hz => simp
  | ha _ _ hx hy =>
    simp only [map_add,LinearMap.add_apply,hx,hy,add_sub_add_comm]
  | hs c _ hx =>
    simp only [map_smul,map_smulₛₗ,LinearMap.smul_apply,hx,smul_sub]

theorem fixed_iff (z : F.J.B.V) :
    z ∈ F.fixedSpace ↔ Intertwines A.U D.unitAction (F.E.contraction z) := by
  simp only [fixedSpace,Joint.fixedSpace,mem_iInf,LinearMap.mem_ker]
  constructor
  · rintro hz ⟨⟨i,j⟩,hij⟩ u
    apply sub_eq_zero.mp
    rw [← h.contract_action i j hij,hz j i hij.symm,map_zero,LinearMap.zero_apply]
  intro he i j hij
  apply F.contraction_injective h.positive
  apply LinearMap.ext
  intro u
  rw [h.contract_action j i hij.symm,he ⟨(j,i),hij.symm⟩,sub_self,map_zero,LinearMap.zero_apply]

omit h in
theorem harmonic_eq (η : Dominant r s) :
    (F.W.initial η).map F.ι = F.tensors (F.E.poly.initial η) ⊓ F.fixedSpace := by
  let d := degree 0 (D.q-D.p) η.val
  apply le_antisymm
  · rintro _ ⟨w,hw,rfl⟩
    have ht : F.ι w ∈ (F.W.grade d).map F.ι := ⟨w,hw.1,rfl⟩
    rw [F.grade_eq] at ht
    refine ⟨?_,ht.2⟩
    apply Split.highest_submodule_images F.E.poly.rational (F.J.G.differential_decomposition F.J.B).1 _
      F.intertwines (F.E.poly.stable d) η (F.tensors (F.E.poly.initial η))
      (fun x u hu ↦ subset_span ⟨u,hu,x,rfl⟩)
    refine ⟨?_,F.compact.map_highest hw.2⟩
    exact (show F.tensors (F.E.poly.grade d) ≤ _ from span_le.mpr (by
      rintro _ ⟨u,hu,x,rfl⟩
      exact subset_span ⟨x,u,hu,rfl⟩)) ht.1
  rintro v ⟨hv,hf⟩
  have hg : v ∈ (F.W.grade d).map F.ι := by
    rw [F.grade_eq]
    exact ⟨F.tensors_mono inf_le_left hv,hf⟩
  have hl : F.tensors (F.E.poly.initial η) ≤ F.J.G.hw F.J.B η := by
    refine span_le.mpr ?_
    rintro _ ⟨u,hu,x,rfl⟩
    exact (F.intertwines x).map_highest hu.2
  obtain ⟨w,hw,rfl⟩ := hg
  refine ⟨w,⟨hw,?_⟩,rfl⟩
  intro i j hij
  apply F.injective
  rw [F.compact ⟨(i,j),same_row hij⟩,map_smul]
  exact hl hv i j hij

end Unitary
end Actions
end Stage
end Upq.Oscillator
end
