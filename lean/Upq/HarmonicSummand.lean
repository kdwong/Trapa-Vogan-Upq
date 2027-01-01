import Upq.HarmonicCoordinates
import Upq.CompactInterpolation

/-! # Invariant tensors of one compact summand -/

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
open scoped TensorProduct
variable {A} {Q : Shape D.p D.q}
namespace Frames
variable (b₀ : A.Frames a b Q) (i : D.Summand a b Q) (ha : A.Unitary)

abbrev summand := cyclicSpan A.U (b₀.vector i)

abbrev dim := Module.finrank ℂ (b₀.summand i)

def basis (ha : A.Unitary) : Sesqui.Frame (F.E.ω 1) (b₀.summand i) (b₀.dim i) :=
  let _ := finite_cyclicSpan ha.rational (b₀.vector i)
  Sesqui.frame F.E.metric_symm ha.positive _ rfl

include ha
theorem dim_pos : 0 < b₀.dim i := by
  let _ := finite_cyclicSpan ha.rational (b₀.vector i)
  have hs := self_mem_cyclicSpan (b₀.highest_mem i)
  let _ : Nontrivial (b₀.summand i) :=
    ⟨⟨⟨_,hs⟩,0,fun h ↦ b₀.nonzero i (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos

theorem exists_tensor (x : highest D.unitAction i.1.val) :
    ∃ z : Harmonic F.W Q, F.ι z.val ∈ F.tensors (b₀.summand i) ∧ b₀.coordinate i ha z = x := by
  obtain ⟨L,hL,hx⟩ := interpolate ha.rational D.rational (b₀.highest_mem i)
    (b₀.nonzero i) x.property
  let e := b₀.basis i ha
  let z := ∑ k, F.E.pure (e.e k) (L (e.e k))
  have ht : z ∈ F.tensors (b₀.summand i) :=
    sum_mem (fun k _ ↦ subset_span ⟨_,e.mem k,_,rfl⟩)
  have he : F.E.contraction z = L.comp (Upq.Compact.Projection.proj e) := by
    apply LinearMap.ext
    intro v
    simp only [z,map_sum,LinearMap.sum_apply,F.E.contraction_pure,LinearMap.comp_apply,
      Upq.Compact.Projection.apply,map_smul]
  have hz : z ∈ (Harmonic F.W Q).map F.ι := by
    rw [Unitary.harmonic_eq]
    refine ⟨F.tensors_mono (cyclicSpan_le (ha.first_stable _) (b₀.mem i)) ht,?_⟩
    apply (ha.fixed_iff z).mpr
    rw [he]
    exact hL.comp (Upq.Compact.Projection.equivariant e ha.rational ha.adjoint)
  obtain ⟨v,hv,hz⟩ := hz
  refine ⟨⟨v,hv⟩,hz.symm ▸ ht,Subtype.ext ?_⟩
  change F.E.contraction (F.ι v) (b₀.vector i) = x.val
  rw [hz,he,LinearMap.comp_apply,
    Upq.Compact.Projection.self _ (self_mem_cyclicSpan (b₀.highest_mem i)),hx]

theorem off {z : Harmonic F.W Q} (hz : F.ι z.val ∈ F.tensors (b₀.summand i))
    {k : D.Summand a b Q} (hne : i ≠ k) : b₀.coordinate k ha z = 0 := by
  apply Subtype.ext
  change F.E.contraction (F.ι z.val) (b₀.vector k) = 0
  rw [← F.expand (b₀.basis i ha) hz,map_sum,LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [F.E.contraction_pure,ha.adjoint.orthogonal ha.rational (b₀.highest_mem i)
    (b₀.orthogonal i ha k hne) _ ((b₀.basis i ha).mem j)
    _ (self_mem_cyclicSpan (b₀.highest_mem k)),zero_smul]

theorem metric {z : Harmonic F.W Q} (hz : F.ι z.val ∈ F.tensors (b₀.summand i))
    (y : Harmonic F.W Q) :
    F.m y.val z.val = (b₀.dim i : ℂ) *
      D.H.toForm (b₀.coordinate i ha z).val (b₀.coordinate i ha y).val := by
  let e := b₀.basis i ha
  have had : Adjoint D.unitAction D.H.toForm := D.compact_adjoint
  change F.E.matrix 1 (F.ι y.val) (F.ι z.val) = _
  conv_lhs => rhs; rw [← F.expand e hz]
  rw [map_sum]
  have hc (j) := ha.adjoint.coefficient ha.rational had (b₀.highest_mem i) (b₀.unit i)
    (intertwining ha z) (intertwining ha y) (e.mem j) (e.mem j)
  have ht (j) : F.E.matrix 1 (F.ι y.val)
      (F.E.pure (e.e j) (F.E.contraction (F.ι z.val) (e.e j))) =
      D.H.toForm (b₀.coordinate i ha z).val (b₀.coordinate i ha y).val := by
    rw [← F.E.contraction_apply,hc j,e.unit,mul_one]
    rfl
  simp only [ht,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end Frames
end Actions
end Stage
end Upq.Oscillator
end
