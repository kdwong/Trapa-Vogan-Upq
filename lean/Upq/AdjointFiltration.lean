import Upq.Enveloping
import ClassicalFPP.PBWAdjointSymbol
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! # The adjoint action on the PBW filtration -/

noncomputable section
open ClassicalFPP TauCeti.UniversalEnvelopingAlgebra
namespace Upq.Kernel
open Upq.Compact
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q n : ℕ}

namespace PBW

abbrev level (n : ℕ) : Submodule ℂ (UEA p q) :=
  pbwFiltration ℂ (UnitaryMatrixLie p q) n

theorem exhaustive (u : UEA p q) : ∃ n, u ∈ level n :=
  exists_mem_pbwFiltration ℂ _ u

theorem finite (p q n : ℕ) : FiniteDimensional ℂ (level (p := p) (q := q) n) := by
  rw [level, pbwFiltration_eq_pow]
  apply Module.Finite.iff_fg.mpr
  exact (Submodule.FG.sup (Submodule.fg_of_isUnit isUnit_one)
    (Submodule.fg_range _)).pow n

/-- The matrix units in the order used by the two rows. -/
def basis (p q : ℕ) : Module.Basis (Index p q × Index p q) ℂ (UnitaryMatrixLie p q) :=
  (Matrix.stdBasis ℂ _ _).reindex (Equiv.prodCongr finSumFinEquiv finSumFinEquiv).symm

@[simp] theorem basis_apply (i j : Index p q) : basis p q (i,j) = unitMatrix i j := by
  rw [basis, Module.Basis.reindex_apply, Matrix.stdBasis_eq_single]
  rfl

@[instance_reducible] def basisOrder (p q : ℕ) : LinearOrder (Index p q × Index p q) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

attribute [local instance] basisOrder

theorem ad_level {u : UEA p q} (hu : u ∈ level n) (i j : Index p q) :
    ad i j u ∈ level n :=
  (pbwSymbol_envelopingAdjoint (basis p q) (unitMatrix i j) hu).1

end PBW

theorem ad_product (a b : Index p q) (u v : UEA p q) :
    ad a b (u*v) = ad a b u * v + u * ad a b v := by
  simp only [ad_apply,mul_sub,sub_mul,mul_assoc]
  abel

theorem ad_entry (i j k l : Index p q) :
    ad i j (e k l) = (if j = k then e i l else 0) - (if i = l then e k j else 0) := by
  have he := units_bracket (Algebra.lmul ℂ (UEA p q)) i j k l 1
  change e i j * (e k l * 1) - e k l * (e i j * 1) =
    (if j = k then e i l * 1 else 0) - (if i = l then e k j * 1 else 0) at he
  simpa only [ad_apply, mul_one] using he

private theorem ad_integral (x : UEA p q) :
    x ∈ Submodule.span ℂ {u | IntegralVector ad u} := by
  let S := Submodule.span ℂ {u : UEA p q | IntegralVector ad u}
  have hm : S * S ≤ S := by
    unfold S
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,⟨a,ha⟩,v,⟨b,hb⟩,rfl⟩
    apply Submodule.subset_span
    refine ⟨a+b,fun i ↦ ?_⟩
    rw [ad_product, ha, hb, smul_mul_assoc, mul_smul_comm, Pi.add_apply, Int.cast_add, add_smul]
  change x ∈ S
  induction x using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι X =>
    let L := (UniversalEnvelopingAlgebra.ι ℂ (L := UnitaryMatrixLie p q)).toLinearMap
    have ht : ⊤ ≤ S.comap L := by
      rw [← (PBW.basis p q).span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,j⟩,rfl⟩
      rw [PBW.basis_apply]
      apply Submodule.subset_span
      change IntegralVector ad (e i j)
      refine ⟨fun a ↦ (if a = i then 1 else 0) - (if a = j then 1 else 0),fun a ↦ ?_⟩
      rw [ad_entry]
      split_ifs with hi hj <;> simp_all only [ite_true, ite_false, Int.cast_neg, Int.cast_one, Int.cast_zero,
        sub_zero, zero_sub, sub_self, zero_smul, one_smul, neg_smul]
    exact ht Submodule.mem_top
  | algebraMap r =>
    apply Submodule.subset_span
    exact ⟨0, fun i ↦ by rw [ad_apply, Algebra.commutes, sub_self]; simp⟩
  | add _ _ hu hv => exact S.add_mem hu hv
  | mul _ _ hu hv => exact hm (Submodule.mul_mem_mul hu hv)

/-- The adjoint representation is locally finite with integral weights.
Local finiteness follows from preservation of the ordinary PBW filtration. -/
theorem adjointRational (p q : ℕ) : Rational (ad (p := p) (q := q)) := by
  refine ⟨?_, ?_, ad_integral⟩
  · intro i j k l _ _ u
    have he := ad_entry i j k l
    have h : ad i j (ad k l u) - ad k l (ad i j u) =
        ad i j (e k l) * u - u * ad i j (e k l) := by
      simp only [ad_apply]
      noncomm_ring
    rw [h,he]
    split_ifs <;> simp [sub_mul,mul_sub] <;> abel
  · intro u
    obtain ⟨n,hn⟩ := PBW.exhaustive u
    exact ⟨PBW.level n,hn,fun i j _ _ hv ↦ PBW.ad_level hv i j,PBW.finite p q n⟩

end Upq.Kernel
