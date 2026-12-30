import ClassicalFPP.VermaCartanSymbol
import ClassicalFPP.VermaAdjointRootSymbol
import ClassicalFPP.TensorEnvelopingSeparation
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.NegativeRootPBWBasis
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.CartanWeightBasis

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open UniversalEnvelopingAlgebra MvPolynomial
open scoped BigOperators

namespace ClassicalFPP.PositiveCartan

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [IsKilling ℂ g] (C : PositiveCartan g)

local notation "b" => C.positiveBorel
local notation "p" => positiveRootSubalgebra C.h C.positiveElement
local notation "U" => UniversalEnvelopingAlgebra ℂ g

private theorem positiveBorel_toSubmodule :
    (b).toSubmodule = C.h.toSubmodule ⊔ (p).toSubmodule := by
  let reverse : PositiveCartan g :=
    { h := C.h
      positiveElement := -C.positiveElement
      regular := fun α ↦ by
        simpa only [map_neg, Complex.neg_re, neg_ne_zero] using C.regular α }
  have h := reverse.negativeBorel_toSubmodule
  change (nonnegativeRootSubalgebra C.h (- -C.positiveElement)).toSubmodule =
    C.h.toSubmodule ⊔ (positiveRootSubalgebra C.h (- -C.positiveElement)).toSubmodule at h
  simpa only [neg_neg] using h

private theorem span_coe_basis {V I : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Submodule ℂ V) (B : Module.Basis I ℂ S) :
    Submodule.span ℂ (Set.range (fun i ↦ (B i : V))) = S := by
  change Submodule.span ℂ (Set.range (S.subtype ∘ B)) = S
  rw [Set.range_comp, ← Submodule.map_span, B.span_eq, Submodule.map_top, Submodule.range_subtype]

private theorem exists_fin_basis_with_property {V I T : Type*}
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (v : I → V) (a : I → T) (hspan : Submodule.span ℂ (Set.range v) = ⊤)
    (P : V → T → Prop) (hv : ∀ i, P (v i) (a i)) :
    ∃ (m : ℕ) (B : Module.Basis (Fin m) ℂ V) (w : Fin m → T), ∀ i, P (B i) (w i) := by
  obtain ⟨J, hJ, B, j, hB⟩ := exists_basis_subfamily_of_finite_of_span_eq_top v hspan
  let e := @Fintype.equivFin J hJ
  refine ⟨_, B.reindex e, a ∘ j ∘ e.symm, fun i ↦ ?_⟩
  rw [Module.Basis.reindex_apply, hB]
  exact hv (j (e.symm i))

set_option maxHeartbeats 420000 in
/-- The positive Borel has a finite basis of Cartan eigenvectors. -/
theorem exists_positiveBorel_weight_basis :
    ∃ (m : ℕ) (bp : Module.Basis (Fin m) ℂ b) (μ : Fin m → Module.Dual ℂ C.h),
      ∀ i (Y : C.h), ⁅(Y : g), (bp i : g)⁆ = μ i Y • (bp i : g) := by
  classical
  obtain ⟨m, bp, μ, _, hμ⟩ : ∃ (m : ℕ) (bp : Module.Basis (Fin m) ℂ p)
      (μ : Fin m → Module.Dual ℂ C.h),
      (∀ i, (μ i (-C.positiveElement)).re < 0) ∧
      ∀ i (Y : C.h), ⁅(Y : g), (bp i : g)⁆ = μ i Y • (bp i : g) := by
    have h := exists_negativeRootSubalgebra_weight_basis C.h (-C.positiveElement)
    dsimp only at h
    rwa [neg_neg] at h
  let H := Module.finBasis ℂ C.h
  let v : Fin (Module.finrank ℂ C.h) ⊕ Fin m → g :=
    Sum.elim (fun i ↦ (H i : g)) (fun j ↦ (bp j : g))
  let wt := Sum.elim (fun _ : Fin (Module.finrank ℂ C.h) ↦ (0 : Module.Dual ℂ C.h)) μ
  have hs : Submodule.span ℂ (Set.range v) = (b).toSubmodule := by
    change Submodule.span ℂ (Set.range (Sum.elim (fun i ↦ (H i : g))
      (fun j ↦ (bp j : g)))) = (b).toSubmodule
    rw [Set.Sum.elim_range, Submodule.span_union,
      span_coe_basis C.h.toSubmodule H, span_coe_basis (p).toSubmodule bp,
      C.positiveBorel_toSubmodule]
  have hv (i) : v i ∈ (b).toSubmodule := by
    rw [← hs]
    exact Submodule.subset_span ⟨i, rfl⟩
  refine exists_fin_basis_with_property (fun i ↦ (⟨v i, hv i⟩ : b)) wt
    ((Submodule.span_range_subtype_eq_top_iff (b).toSubmodule hv).mpr hs)
    (fun x a ↦ ∀ Y : C.h, ⁅(Y : g), (x : g)⁆ = a Y • (x : g)) ?_
  intro i Y
  cases i with
  | inl i =>
    change ⁅(Y : g), (H i : g)⁆ = (0 : Module.Dual ℂ C.h) Y • (H i : g)
    rw [LinearMap.zero_apply, zero_smul]
    exact congrArg Subtype.val (trivial_lie_zero C.h C.h Y (H i))
  | inr i => exact hμ i Y

set_option maxHeartbeats 950000 in
/-- The lowest-weight Verma modules, with all Cartan weights, jointly
detect elements of the universal enveloping algebra. -/
theorem lowestWeightVermaAnnihilator_eq_bot : C.lowestWeightVermaAnnihilator = ⊥ := by
  classical
  by_contra hn
  obtain ⟨m, bp, μ, hμ⟩ := C.exists_positiveBorel_weight_basis
  obtain ⟨n, bn, ν, hnneg, hν⟩ :=
    exists_negativeRootSubalgebra_weight_basis C.h C.positiveElement
  let B := C.positiveBorelPBWBasis bp bn
  let α (i : Fin m ⊕ₗ Fin n) := Sum.elim μ ν (ofLex i)
  have hα (i : Fin m ⊕ₗ Fin n) (Y : C.h) : ⁅(Y : g), B i⁆ = α i Y • B i := by
    obtain ⟨i | i, rfl⟩ := toLex.surjective i
    · simpa only [B, α, C.positiveBorelPBWBasis_inl, ofLex_toLex, Sum.elim_inl] using hμ i Y
    · simpa only [B, α, C.positiveBorelPBWBasis_inr, ofLex_toLex, Sum.elim_inr] using hν i Y
  let w := C.cartanRootDegree α
  have hw (i : Fin n) : w (Sum.inrₗ i) = 1 := by
    have hv : ν i ≠ 0 := by
      intro hz
      have hh := hnneg i
      simp [hz] at hh
    change (if ν i = 0 then 0 else 1 : ℕ) = 1
    exact if_neg hv
  obtain ⟨d, hd⟩ := exists_pbwIdealSymbols_ne_bot B C.lowestWeightVermaAnnihilator hn
  apply hd
  apply C.pbwIdealSymbols_eq_bot_of_zero_cartanComponent B α C.lowestWeightVermaAnnihilator d
  · rintro f ⟨u, ⟨hu, _⟩, rfl⟩
    exact C.weightedCartanComponent_pbwSymbol_eq_zero bp bn w hw
      (C.lowestWeightVermaAnnihilator_le_negativeNilradicalLeftIdeal hu) d
  · exact hα

set_option maxHeartbeats 420000 in
/-- The shifted central polynomial is zero under the universal tensor action. -/
theorem exists_tensorShiftPolynomial_universal
    {F I : Type*} [AddCommGroup F] [Module ℂ F] [Module.Finite ℂ F] [Fintype I]
    (d : g →ₗ⁅ℂ⁆ Module.End ℂ F) (B : Module.Basis I ℂ F)
    (μ : I → Module.Dual ℂ C.h)
    (hB : ∀ i (x : C.h), d (x : g) (B i) = μ i x • B i) (z : C.Center) :
    ∃ q : Polynomial C.Center,
      (∀ lam : Module.Dual ℂ C.h, q.map (C.centralCharacter lam).toRingHom =
        ∏ i : I, (Polynomial.X - Polynomial.C (C.centralCharacter (lam + μ i) z))) ∧
      universalTensorCentralPolynomial d z q = 0 := by
  obtain ⟨q, hq, hTest⟩ := C.exists_tensorShiftPolynomial_annihilates_lowestWeightVerma d B μ hB z
  have hsep (u : U) (hu : ∀ ν : Module.Dual ℂ C.h,
      lift ℂ (C.lowestWeightVermaAction ν) u = 0) : u = 0 := by
    have hm := (C.mem_lowestWeightVermaAnnihilator_iff u).mpr hu
    simpa only [C.lowestWeightVermaAnnihilator_eq_bot, Submodule.mem_bot] using hm
  refine ⟨q, hq, ?_⟩
  exact @tensorEnvelopingSpecialization_family_separates
    g F I (Module.Dual ℂ C.h) _ _ _ _ _ B C.LowestWeightVerma
    (fun ν => inferInstance) (fun ν => inferInstance)
    C.lowestWeightVermaAction hsep (universalTensorCentralPolynomial d z q) hTest

/-- The shifted central factors annihilate the tensor product with any
module of the specified infinitesimal character. -/
theorem tensor_shiftProduct_aeval_eq_zero_of_infinitesimalCharacter
    {F I V : Type*} [AddCommGroup F] [Module ℂ F] [Module.Finite ℂ F] [Fintype I]
    [AddCommGroup V] [Module ℂ V]
    (d : g →ₗ⁅ℂ⁆ Module.End ℂ F) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (B : Module.Basis I ℂ F) (μ : I → Module.Dual ℂ C.h)
    (hB : ∀ i (x : C.h), d (x : g) (B i) = μ i x • B i)
    (lam : Module.Dual ℂ C.h) (hχ : HasInfinitesimalCharacter σ (C.centralCharacter lam))
    (z : C.Center) :
    Polynomial.aeval (lift ℂ (diagonalTensorLieAction d σ) z.val)
      (∏ i : I, (Polynomial.X - Polynomial.C (C.centralCharacter (lam + μ i) z))) = 0 := by
  obtain ⟨q, hq, hz⟩ := C.exists_tensorShiftPolynomial_universal d B μ hB z
  have e := congrArg (tensorEnvelopingSpecialization σ) hz
  rwa [map_zero, tensorEnvelopingSpecialization_universalTensorCentralPolynomial d σ _ hχ,
    hq lam] at e

end ClassicalFPP.PositiveCartan


