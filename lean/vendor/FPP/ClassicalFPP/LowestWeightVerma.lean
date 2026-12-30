import SharedGK.Modules.Basic
import ClassicalFPP.TensorLowestWeightPolynomial
import ClassicalFPP.LowestWeightTriangular
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.VermaSingularVectors

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open TauCeti.UniversalEnvelopingAlgebra

namespace ClassicalFPP.PositiveCartan

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [IsKilling ℂ g] (C : PositiveCartan g)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

private structure LowestWeightInducingData (ν : Module.Dual ℂ C.h) where
  cartan_le : C.h ≤ C.negativeBorel
  negative_le : C.negativeNilradical ≤ C.negativeBorel
  action : C.negativeBorel →ₗ⁅ℂ⁆ Module.End ℂ ℂ
  cartan (x : C.h) (c : ℂ) : action (C.h.inclusion cartan_le x) c = ν x • c
  negative (x : C.negativeNilradical) (c : ℂ) :
    action (C.negativeNilradical.inclusion negative_le x) c = 0

private def lowestWeightInducingData (ν : Module.Dual ℂ C.h) : C.LowestWeightInducingData ν :=
  Classical.choice (by
    have hreg (α : C.h.root) : (α.1 (-C.positiveElement)).re ≠ 0 := by
      simpa only [map_neg, Complex.neg_re, neg_ne_zero] using C.regular α
    obtain ⟨hh, hn, d, hd, hz⟩ :=
      (exists_nonnegativeRootSubalgebra_inducing_action C.h _ hreg ν).2
    exact ⟨⟨hh, hn, d, hd, hz⟩⟩)

/-- The action of the opposite Borel with Cartan weight `ν` and trivial
negative nilradical action. -/
def lowestWeightInducingAction (ν : Module.Dual ℂ C.h) :
    C.negativeBorel →ₗ⁅ℂ⁆ Module.End ℂ ℂ :=
  (C.lowestWeightInducingData ν).action

/-- The lowest-weight Verma module of weight `ν`, induced algebraically
from the one-dimensional representation of the opposite Borel. -/
abbrev LowestWeightVerma (ν : Module.Dual ℂ C.h) :=
  compactLieInducedModule C.negativeBorel (C.lowestWeightInducingAction ν)

/-- The class of the tensor of the two units in the lowest-weight Verma module. -/
def lowestWeightVermaGenerator (ν : Module.Dual ℂ C.h) : C.LowestWeightVerma ν :=
  compactLieInducedGenerator C.negativeBorel (C.lowestWeightInducingAction ν) 1

/-- The Lie algebra acts on the lowest-weight Verma module through the
left action of its enveloping algebra. -/
def lowestWeightVermaAction (ν : Module.Dual ℂ C.h) :
    g →ₗ⁅ℂ⁆ Module.End ℂ (C.LowestWeightVerma ν) :=
  (Algebra.lsmul ℂ ℂ (C.LowestWeightVerma ν) :
    U →ₐ[ℂ] Module.End ℂ (C.LowestWeightVerma ν)).toLieHom.comp ι

@[simp] theorem lift_lowestWeightVermaAction (ν : Module.Dual ℂ C.h)
    (u : U) (v : C.LowestWeightVerma ν) :
    lift ℂ (C.lowestWeightVermaAction ν) u v = u • v := by
  have e : lift ℂ (C.lowestWeightVermaAction ν) =
      (Algebra.lsmul ℂ ℂ (C.LowestWeightVerma ν) :
        U →ₐ[ℂ] Module.End ℂ (C.LowestWeightVerma ν)) := by
    exact (lift ℂ).apply_symm_apply _
  rw [e]
  rfl

theorem lowestWeightVermaGenerator_cyclic (ν : Module.Dual ℂ C.h)
    (v : C.LowestWeightVerma ν) :
    ∃ u : U, u • C.lowestWeightVermaGenerator ν = v := by
  let j := compactLieInducedGenerator C.negativeBorel (C.lowestWeightInducingAction ν)
  let f : U →ₗ[U] C.LowestWeightVerma ν :=
    LinearMap.toSpanSingleton U (C.LowestWeightVerma ν) (j 1)
  have hgen : Set.range j ⊆ f.range := by
    rintro _ ⟨z, rfl⟩
    refine ⟨algebraMap ℂ U z, ?_⟩
    change algebraMap ℂ U z • j 1 = j z
    rw [IsScalarTower.algebraMap_smul, ← map_smul, smul_eq_mul, mul_one]
  have h : f.range = ⊤ := by
    rw [eq_top_iff, ← compactLieInducedGenerator_span C.negativeBorel
      (C.lowestWeightInducingAction ν)]
    exact Submodule.span_le.mpr hgen
  exact LinearMap.range_eq_top.mp h v

theorem lowestWeightVermaGenerator_cartan (ν : Module.Dual ℂ C.h) (x : C.h) :
    ι (x : g) • C.lowestWeightVermaGenerator ν = ν x • C.lowestWeightVermaGenerator ν := by
  let d := C.lowestWeightInducingData ν
  let y := C.h.inclusion d.cartan_le x
  let j := compactLieInducedGenerator C.negativeBorel d.action
  change ι (x : g) • j 1 = ν x • j 1
  calc
    ι (x : g) • j 1 = j (d.action y 1) := compactLieInducedGenerator_intertwines _ _ y 1
    _ = j (ν x • 1) := congrArg j (d.cartan x 1)
    _ = ν x • j 1 := j.map_smul _ _

theorem lowestWeightVermaGenerator_negative (ν : Module.Dual ℂ C.h) (x : C.negativeNilradical) :
    ι (x : g) • C.lowestWeightVermaGenerator ν = 0 := by
  let d := C.lowestWeightInducingData ν
  let y := C.negativeNilradical.inclusion d.negative_le x
  let j := compactLieInducedGenerator C.negativeBorel d.action
  change ι (x : g) • j 1 = 0
  have hy : (y : g) = (x : g) := LieSubalgebra.coe_inclusion d.negative_le x
  have he : ι (y : g) • j 1 = j (d.action y 1) :=
    compactLieInducedGenerator_intertwines C.negativeBorel d.action y 1
  have hz : j (d.action y 1) = 0 := (congrArg j (d.negative x 1)).trans j.map_zero
  exact (congrArg (fun t : g ↦ ι t • j 1) hy).symm.trans (he.trans hz)

set_option maxHeartbeats 800000 in
theorem lowestWeightVermaGenerator_ne_zero (ν : Module.Dual ℂ C.h) :
    C.lowestWeightVermaGenerator ν ≠ 0 := by
  let p := (positiveRootSubalgebra C.h C.positiveElement).toSubmodule
  obtain ⟨L, hL, _⟩ := exists_compactLieInduced_PBW_equiv C.negativeBorel
    (C.lowestWeightInducingAction ν) p C.negativeBorel_isCompl_positive
    (Module.finBasis ℂ p) (Module.finBasis ℂ C.negativeBorel)
  have e := hL 0 1
  simp only [Finsupp.toMultiset_zero, Multiset.sort_zero, pbwMonomial_nil, one_smul] at e
  intro h
  rw [← lowestWeightVermaGenerator, h, map_zero] at e
  exact one_ne_zero (by simpa only [Finsupp.zero_apply, Finsupp.single_eq_same] using
    (DFunLike.congr_fun e 0).symm)

set_option maxHeartbeats 900000 in
/-- A single universal central polynomial has zero action after specialization
to every lowest-weight Verma module. -/
theorem exists_tensorShiftPolynomial_annihilates_lowestWeightVerma
    {F I : Type*} [AddCommGroup F] [Module ℂ F] [Module.Finite ℂ F] [Fintype I]
    (d : g →ₗ⁅ℂ⁆ Module.End ℂ F) (B : Module.Basis I ℂ F)
    (μ : I → Module.Dual ℂ C.h)
    (hB : ∀ i (x : C.h), d (x : g) (B i) = μ i x • B i) (z : C.Center) :
    ∃ q : Polynomial C.Center,
      (∀ lam : Module.Dual ℂ C.h, q.map (C.centralCharacter lam).toRingHom =
        ∏ i : I, (Polynomial.X - Polynomial.C (C.centralCharacter (lam + μ i) z))) ∧
      ∀ ν : Module.Dual ℂ C.h, tensorEnvelopingSpecialization (C.lowestWeightVermaAction ν)
        (universalTensorCentralPolynomial d z q) = 0 := by
  obtain ⟨q, hq⟩ := C.exists_tensorShiftPolynomial_of_weight_basis d B μ hB z
  refine ⟨q, hq, fun ν ↦ ?_⟩
  have hw : ν - C.rho + C.rho = ν := sub_add_cancel _ _
  apply C.tensorEnvelopingSpecialization_eq_zero_of_cyclic_lowestWeight d
    (C.lowestWeightVermaAction ν) B μ hB (ν - C.rho) (C.lowestWeightVermaGenerator ν)
  · simpa only [C.lift_lowestWeightVermaAction] using C.lowestWeightVermaGenerator_cyclic ν
  · rw [hw]
    exact C.lowestWeightVermaGenerator_cartan ν
  · exact C.lowestWeightVermaGenerator_negative ν
  · exact hq (ν - C.rho)

end ClassicalFPP.PositiveCartan

