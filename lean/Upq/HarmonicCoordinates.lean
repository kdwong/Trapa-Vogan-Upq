import Upq.HarmonicFrames

/-! # A compact invariant is determined by its highest contractions -/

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
variable (b₀ : A.Frames a b Q) (ha : A.Unitary) (i : D.Summand a b Q)

theorem tensors (z : Harmonic F.W Q) :
    F.ι z.val ∈ F.tensors (F.E.poly.initial (Q.target r s)) ⊓ F.fixedSpace := by
  rw [← Unitary.harmonic_eq]
  exact ⟨_,z.property,rfl⟩

theorem intertwining (ha : A.Unitary) (z : Harmonic F.W Q) :
    Intertwines A.U D.unitAction (F.E.contraction (F.ι z.val)) :=
  (ha.fixed_iff _).mp (tensors z).2

def coordinate (ha : A.Unitary) : Harmonic F.W Q →ₗ⋆[ℂ] highest D.unitAction i.1.val :=
  (((F.E.contraction.comp F.ι).comp (Harmonic F.W Q).subtype).flip
    (b₀.vector i)).codRestrict _ fun z ↦
      (intertwining ha z).map_highest (b₀.highest_mem i)

theorem coordinate_apply (ha : A.Unitary) (z : Harmonic F.W Q) :
    (b₀.coordinate i ha z).val = F.E.contraction (F.ι z.val) (b₀.vector i) := rfl

theorem ext_zero (ha : A.Unitary) {z : Harmonic F.W Q}
    (h : ∀ k, b₀.coordinate k ha z = 0) : z = 0 := by
  let L := F.E.contraction (F.ι z.val)
  have hi : Intertwines A.U D.unitAction L := intertwining ha z
  have ht (μ : D.Weight) : A.jointTop Q μ ≤ LinearMap.ker L := by
    apply (b₀ μ).belongs
    intro j
    by_cases ho : D.G.Occurs D.X μ
    · let k : D.Summand a b Q := ⟨⟨μ,ho,Nat.zero_lt_of_lt j.isLt⟩,j⟩
      exact LinearMap.mem_ker.mpr (congrArg Subtype.val (h k))
    have hw := hi.map_highest ((b₀ μ).mem j).2
    rw [D.no_highest ho,mem_bot] at hw
    exact LinearMap.mem_ker.mpr hw
  have hs : Stable A.U (LinearMap.ker L) := by
    intro j k hjk u hu
    rw [LinearMap.mem_ker,hi ⟨(j,k),hjk⟩,LinearMap.mem_ker.mp hu,map_zero]
  have hk : F.E.poly.initial (Q.target r s) ≤ LinearMap.ker L :=
    (Split.span_all ha.rational (ha.first_stable _)).trans
      (Split.part_le hs (fun μ _ ↦ ht μ))
  apply Subtype.ext
  apply F.injective
  exact (F.on_tensors ha.positive (tensors z).1
    (fun v hv ↦ LinearMap.mem_ker.mp (hk hv))).trans (map_zero F.ι).symm

theorem ext (ha : A.Unitary) {z w : Harmonic F.W Q}
    (h : ∀ k, b₀.coordinate k ha z = b₀.coordinate k ha w) : z = w := by
  apply sub_eq_zero.mp
  exact b₀.ext_zero ha (fun k ↦ by rw [map_sub,h k,sub_self])

end Frames
end Actions
end Stage
end Upq.Oscillator
end
