import ClassicalFPP.RelativeEnvelopingCoordinates
import ClassicalFPP.RelativeKoszulSymbol
import ClassicalFPP.FinsuppFilteredGraded

noncomputable section

namespace ClassicalFPP.LieCochain

open scoped TensorProduct
open TauCeti.UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g I J : Type*} [LieRing g] [LieAlgebra ℂ g] [LinearOrder I] [LinearOrder J]
  (H : LieSubalgebra ℂ g) {P : Submodule ℂ g} (hP : IsCompl P H.toSubmodule)
  (b : Module.Basis I ℂ P) (e : Module.Basis J ℂ H)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "W" => g ⧸ H.toSubmodule
private abbrev envBracket : g →ₗ[ℂ] g →ₗ[ℂ] g := (LieAlgebra.ad ℂ g).toLinearMap
local instance gradedCoordinateChainsAddCommGroup (n : ℕ) : AddCommGroup (Chains g U n) := TensorProduct.addCommGroup
local notation "RelChain" => RelativeChains envelopingChainAction envBracket H.toSubmodule
private abbrev qChain (n : ℕ) : Chains g U n →ₗ[ℂ] RelChain n :=
  (relativeChainRelations envelopingChainAction envBracket H.toSubmodule n).mkQ
local notation "E" => relativeEnvelopingPBWCoordinates H hP b e
local notation "F" => totalRelativeEnvelopingFiltration H
private abbrev shiftedDegree (n : ℕ) (α : I →₀ ℕ) : ℕ := α.degree + n
private abbrev relBoundary (n : ℕ) :=
  relativeBoundary envelopingChainAction envBracket H.toSubmodule
    (fun x y ↦ (lie_skew y x).symm) envelopingChainAction_compatible (fun x y z ↦ leibniz_lie x y z) n

theorem relativeEnvelopingPBWCoordinates_map_totalFiltration (n r : ℕ) :
    (F n r).map (E n).toLinearMap = finsuppDegreeBound (shiftedDegree (I := I) n) r := by
  unfold totalRelativeEnvelopingFiltration finsuppDegreeBound
  by_cases hr : n ≤ r
  · rw [if_pos hr, relativeEnvelopingPBWCoordinates_map_filtration]
    congr 1
    ext α
    change α.degree ≤ r - n ↔ α.degree + n ≤ r
    omega
  · rw [if_neg hr, Submodule.map_bot]
    have h : {α : I →₀ ℕ | α.degree + n ≤ r} = ∅ := by
      ext α
      change α.degree + n ≤ r ↔ False
      exact iff_false_intro (fun he ↦ hr (by omega))
    rw [h, Finsupp.supported_empty]

/-- The associated graded term is the homogeneous space for the shifted PBW degree. -/
def relativeEnvelopingDegreeEquiv (n r : ℕ) :
    FiltrationSuccessor (F n) r ≃ₗ[ℂ] finsuppDegreePiece (k := ℂ) (V := ⋀[ℂ]^n W) (shiftedDegree (I := I) n) (r + 1) :=
  (filtrationSuccessorCongr (E n) (F n) (finsuppDegreeBound (shiftedDegree (I := I) n))
      (relativeEnvelopingPBWCoordinates_map_totalFiltration H hP b e n) r).trans
    (finsuppDegreeQuotientEquiv (shiftedDegree (I := I) n) r)

@[simp] theorem relativeEnvelopingDegreeEquiv_mk (n r : ℕ) (x : F n (r + 1)) :
    (relativeEnvelopingDegreeEquiv H hP b e n r (Submodule.Quotient.mk x) :
      (I →₀ ℕ) →₀ ⋀[ℂ]^n W) =
        finsuppDegreeProjection (k := ℂ) (shiftedDegree (I := I) n) (r + 1) (E n x) := rfl

/-- The boundary induced on the successive total filtration quotients. -/
def relativeEnvelopingGradedBoundary (n r : ℕ) :
    FiltrationSuccessor (F (n + 1)) r →ₗ[ℂ] FiltrationSuccessor (F n) r :=
  successiveFiltrationMap (F (n + 1)) (F n) (relBoundary H n)
    (fun p ↦ totalRelativeEnvelopingBoundary_filtered H n p) r

private theorem relativeLeadingMonomial_mem (n : ℕ) (α : I →₀ ℕ) (w : ⋀[ℂ]^n g) :
    qChain H n (w ⊗ₜ[ℂ] complementPBWMonomial b α) ∈ F n (α.degree + n) := by
  have hw : complementPBWMonomial b α ∈ pbwFiltration ℂ g α.degree := by
    simpa only [Multiset.length_sort, Finsupp.card_toMultiset_eq_degree] using
      pbwMonomial_mem_pbwFiltration ℂ g (fun j ↦ (b j : g)) (α.toMultiset.sort (· ≤ ·))
  rw [totalRelativeEnvelopingFiltration, if_pos (by omega : n ≤ α.degree + n), Nat.add_sub_cancel_right]
  exact Submodule.mem_map_of_mem (envelopingChainFiltration_tmul w hw)

/-- An ordered monomial and an exterior product determine a homogeneous relative chain. -/
def relativeEnvelopingGradedMonomial (n : ℕ) (α : I →₀ ℕ) (w : ⋀[ℂ]^(n + 1) g) :
    FiltrationSuccessor (F (n + 1)) (α.degree + n) :=
  Submodule.Quotient.mk ⟨qChain H (n + 1) (w ⊗ₜ[ℂ] complementPBWMonomial b α),
    by simpa only [Nat.add_assoc] using relativeLeadingMonomial_mem H b (n + 1) α w⟩

@[simp] theorem relativeEnvelopingDegreeEquiv_monomial (n : ℕ) (α : I →₀ ℕ) (w : ⋀[ℂ]^(n + 1) g) :
    (relativeEnvelopingDegreeEquiv H hP b e (n + 1) (α.degree + n)
      (relativeEnvelopingGradedMonomial H b n α w) : (I →₀ ℕ) →₀ ⋀[ℂ]^(n + 1) W) =
        Finsupp.single α (exteriorPower.map (n + 1) H.toSubmodule.mkQ w) := by
  change finsuppDegreeProjection (k := ℂ) (shiftedDegree (I := I) (n + 1)) (α.degree + n + 1)
    (E (n + 1) (qChain H (n + 1) (w ⊗ₜ[ℂ] complementPBWMonomial b α))) = _
  have h := relativeEnvelopingPBWCoordinates_monomial H hP b e (n + 1) w α
  rw [h]
  exact finsuppDegreeProjection_of_mem_piece _ (Finsupp.single_mem_supported ℂ _ (by
    change α.degree + (n + 1) = α.degree + n + 1
    omega))

/-- In homogeneous PBW coordinates the relative boundary differentiates exterior generators by the Koszul formula. -/
theorem relativeEnvelopingGradedBoundary_monomial (n : ℕ) (α : I →₀ ℕ) (v : Fin (n + 1) → I) :
    (relativeEnvelopingDegreeEquiv H hP b e n (α.degree + n)
      (relativeEnvelopingGradedBoundary H n (α.degree + n)
        (relativeEnvelopingGradedMonomial H b n α
          (exteriorPower.ιMulti ℂ (n + 1) (fun i ↦ (b (v i) : g))))) :
      (I →₀ ℕ) →₀ ⋀[ℂ]^n W) =
    ∑ t : Fin (n + 1), (-1 : ℤ) ^ (t : ℕ) •
      Finsupp.single (α + Finsupp.single (v t) 1)
        (exteriorPower.ιMulti ℂ n (t.removeNth (fun i ↦ H.toSubmodule.mkQ (b (v i) : g)))) := by
  classical
  let f : I → g := fun i ↦ (b i : g)
  let z := qChain H (n + 1) (exteriorPower.ιMulti ℂ (n + 1) (f ∘ v) ⊗ₜ[ℂ] complementPBWMonomial b α)
  let s := qChain H n (envelopingKoszulExpression f α v)
  let p := α.degree + n
  let π := finsuppDegreeProjection (k := ℂ) (V := ⋀[ℂ]^n W) (shiftedDegree (I := I) n) (p + 1)
  have hlow : relBoundary H n z - s ∈ F n p := by
    have h := relativeEnvelopingBoundary_sub_koszul_mem H f α v
    change relBoundary H n z - s ∈ relativeEnvelopingChainFiltration H n α.toMultiset.card at h
    rw [Finsupp.card_toMultiset_eq_degree] at h
    change _ ∈ F n (α.degree + n)
    rw [totalRelativeEnvelopingFiltration, if_pos (by omega : n ≤ α.degree + n), Nat.add_sub_cancel_right]
    exact h
  have hm : E n (relBoundary H n z - s) ∈ finsuppDegreeBound (k := ℂ) (shiftedDegree (I := I) n) p := by
    have h := Submodule.mem_map_of_mem (f := (E n).toLinearMap) hlow
    rwa [relativeEnvelopingPBWCoordinates_map_totalFiltration] at h
  have hzero := finsuppDegreeProjection_eq_zero_of_mem_bound (shiftedDegree (I := I) n) hm
  change π (E n (relBoundary H n z - s)) = 0 at hzero
  rw [map_sub, map_sub, sub_eq_zero] at hzero
  let c (t : Fin (n + 1)) :=
    Finsupp.single (α + Finsupp.single (v t) 1)
      (exteriorPower.ιMulti ℂ n (t.removeNth (fun i ↦ H.toSubmodule.mkQ (b (v i) : g))))
  have hs : E n s = ∑ t : Fin (n + 1), (-1 : ℤ) ^ (t : ℕ) • c t := by
    simp only [s, envelopingKoszulExpression, map_sum, map_zsmul]
    apply Finset.sum_congr rfl
    intro t _
    congr 1
    rw [relativeEnvelopingPBWCoordinates_monomial H hP b e, exteriorPower.map_apply_ιMulti]
    rfl
  have hsupport : E n s ∈ finsuppDegreePiece (k := ℂ) (shiftedDegree (I := I) n) (p + 1) := by
    rw [hs]
    apply Submodule.sum_mem
    intro i _
    exact (finsuppDegreePiece (k := ℂ) (shiftedDegree (I := I) n) (p + 1)).toAddSubgroup.zsmul_mem
      (Finsupp.single_mem_supported ℂ _ (by
        change (α + Finsupp.single (v i) 1).degree + n = p + 1
        rw [map_add, Finsupp.degree_single]
        dsimp only [p]
        omega)) _
  change π (E n (relBoundary H n z)) = _
  exact hzero.trans ((finsuppDegreeProjection_of_mem_piece (shiftedDegree (I := I) n) hsupport).trans hs)

end ClassicalFPP.LieCochain
