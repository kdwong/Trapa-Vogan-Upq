import ClassicalFPP.ParabolicCentralProjection
import ClassicalFPP.RationalInduction
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.VermaPBWWeights

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v

/-- For finitely many strictly positive weights, the monomial exponents of
bounded weighted degree form a finite set. -/
theorem finite_weightBoundedExponents {I : Type*} [Fintype I]
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (c : ℝ) :
    Set.Finite {ν : I →₀ ℕ | (∑ i, (ν i : ℝ) * w i) ≤ c} := by
  classical
  let E : Set (I →₀ ℕ) := {ν | (∑ i, (ν i : ℝ) * w i) ≤ c}
  let N (i : I) := Nat.ceil (c / w i)
  have hN (ν : E) (i : I) : ν.val i ≤ N i := by
    have h : (ν.val i : ℝ) * w i ≤ ∑ j, (ν.val j : ℝ) * w j :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hw j).le) (Finset.mem_univ i)
    have hν : _ ≤ c := ν.property
    have hm : (ν.val i : ℝ) ≤ c / w i := (le_div_iff₀ (hw i)).mpr (h.trans hν)
    have hn : (ν.val i : ℝ) ≤ (N i : ℝ) := hm.trans (Nat.le_ceil _)
    exact_mod_cast hn
  let f : E → ∀ i, Fin (N i + 1) := fun ν i ↦ ⟨ν.val i, Nat.lt_succ_of_le (hN ν i)⟩
  have hf : Function.Injective f := by
    intro ν μ h
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun h i)
  let _ : Finite E := Finite.of_injective f hf
  exact Set.toFinite E

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

/-- The nilradical complements the opposite parabolic. -/
theorem isCompl_radical_oppositeParabolic :
    IsCompl Q.u.toSubmodule Q.oppositeParabolic.toSubmodule := by
  have he : Q.oppositeParabolic.toSubmodule =
      (nonnegativeRootSubalgebra Q.C.h (-Q.grading)).toSubmodule := by
    change Q.l.toSubmodule ⊔ Q.oppositeRadical.toSubmodule = _
    rw [Q.levi_eq_gradingPart, Q.oppositeRadical_eq_gradingPart]
    have hr : (nonnegativeRootSubalgebra Q.C.h (-Q.grading)).toSubmodule =
        Q.gradingPart {z | z.re ≤ 0} := by
      rw [Q.gradingPart_eq_rootSum]
      simp only [nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule,
        Set.mem_ofPred_eq, map_neg, Complex.neg_re, neg_nonneg]
    rw [hr]
    apply le_antisymm
    · refine sup_le (iSup₂_le fun z hz ↦ ?_) (iSup₂_le fun z hz ↦ ?_)
      · exact le_iSup_of_le z (le_iSup_of_le (show z.re ≤ 0 from le_of_eq hz) le_rfl)
      · exact le_iSup_of_le z (le_iSup_of_le (show z.re ≤ 0 from le_of_lt (show z.re < 0 from hz)) le_rfl)
    · refine iSup₂_le fun z hz ↦ ?_
      rcases lt_or_eq_of_le (show z.re ≤ 0 from hz) with hlt | heq
      · have h : Q.gradingAction.eigenspace z ≤ Q.gradingPart {w | w.re < 0} :=
          le_iSup_of_le z (le_iSup (fun _ : z.re < 0 ↦ Q.gradingAction.eigenspace z) hlt)
        exact h.trans le_sup_right
      · have h : Q.gradingAction.eigenspace z ≤ Q.gradingPart {w | w.re = 0} :=
          le_iSup_of_le z (le_iSup (fun _ : z.re = 0 ↦ Q.gradingAction.eigenspace z) heq)
        exact h.trans le_sup_left
  rw [he]
  exact isCompl_positive_nonpositive_rootSubalgebra Q.C.h Q.grading

/-- The parabolic grading element, regarded as an element of the Levi algebra. -/
def gradingInLevi : Q.l :=
  ⟨(Q.grading : 𝔤), by
    change (Q.grading : 𝔤) ∈ Q.l.toSubmodule
    rw [Q.levi_space]
    exact (show Q.C.h.toSubmodule ≤ _ from le_sup_left) Q.grading.property⟩

private theorem list_weight_nonneg {I : Type*} (w : I → ℂ) (hw : ∀ i, 0 < (w i).re)
    (xs : List I) : 0 ≤ ((xs.map w).sum).re := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
      simpa only [List.map_cons, List.sum_cons, Complex.add_re] using add_nonneg (hw i).le ih

/-- Opposite induction admits Poincaré–Birkhoff–Witt coordinates which
diagonalize the grading element and identify nonzero coordinates with
nonempty products of nilradical elements acting on the inducing vectors.
The monomials of bounded real degree form a finite set. -/
theorem exists_oppositeInducedGradingCoordinates_locallyFinite
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V) (s : ℂ)
    (hs : ∀ v, σ Q.gradingInLevi v = s • v) :
    let d := σ.comp Q.oppositeLeviProjection
    ∃ (I : Type g) (deg : (I →₀ ℕ) → ℂ)
      (E : compactLieInducedModule Q.oppositeParabolic d ≃ₗ[ℂ] ((I →₀ ℕ) →₀ V)),
      deg 0 = 0 ∧ (∀ α ≠ 0, 0 < (deg α).re) ∧
      (∀ v, E (compactLieInducedGenerator Q.oppositeParabolic d v) = Finsupp.single 0 v) ∧
      (∀ m α, E (ι (Q.grading : 𝔤) • m) α = (s + deg α) • E m α) ∧
      (∀ α ≠ 0, ∀ v : V, ∃ xs : List Q.u, xs ≠ [] ∧
        E ((xs.map fun x : Q.u ↦ ι (x : 𝔤)).prod • compactLieInducedGenerator Q.oppositeParabolic d v) =
          Finsupp.single α v) ∧
      (∀ c : ℝ, Set.Finite {α | (deg α).re ≤ c}) ∧
      (∀ n m, m ∈ compactLieInducedFiltration Q.oppositeParabolic d n ↔
        ∀ α ∈ (E m).support, Finsupp.degree α ≤ n) := by
  classical
  dsimp only
  let d := σ.comp Q.oppositeLeviProjection
  let j := compactLieInducedGenerator Q.oppositeParabolic d
  let S : Set Q.u := {x | ∃ β : Module.Dual ℂ Q.C.h,
    0 < (β Q.grading).re ∧ (x : 𝔤) ∈ rootSpace Q.C.h (β : Q.C.h → ℂ)}
  have hS : ⊤ ≤ Submodule.span ℂ S :=
    ParabolicPBW.root_vectors_span_subalgebra Q.C.h Q.u {β | 0 < (β Q.grading).re} (by
      rw [Q.radical_eq_gradingPart, Q.gradingPart_eq_rootSum]
      rfl)
  let I := ↥((linearIndepOn_empty ℂ (id : Q.u → Q.u)).extend (Set.empty_subset S))
  let b : Module.Basis I ℂ Q.u := Module.Basis.ofSpan hS
  have hb (i : I) : ∃ β : Module.Dual ℂ Q.C.h,
      0 < (β Q.grading).re ∧ (b i : 𝔤) ∈ rootSpace Q.C.h (β : Q.C.h → ℂ) :=
    Module.Basis.ofSpan_subset hS (Set.mem_range_self i)
  choose β hβ hb using hb
  let w (i : I) : ℂ := β i Q.grading
  let J := Module.Free.ChooseBasisIndex ℂ Q.oppositeParabolic
  let c := Module.Free.chooseBasis ℂ Q.oppositeParabolic
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let : LinearOrder J := IsWellOrder.linearOrder WellOrderingRel
  let word (α : I →₀ ℕ) := α.toMultiset.sort (· ≤ ·)
  let deg (α : I →₀ ℕ) : ℂ := ((word α).map w).sum
  obtain ⟨E, hE, hfiltration⟩ := exists_compactLieInduced_PBW_equiv Q.oppositeParabolic d
    Q.u.toSubmodule Q.isCompl_radical_oppositeParabolic b c
  have h0 : word 0 = [] := by simp [word, Finsupp.toMultiset_zero]
  have hword (α : I →₀ ℕ) (hα : α ≠ 0) : word α ≠ [] := by
    intro h
    apply hα
    have e : α.toMultiset = 0 := by
      simpa only [word, Multiset.sort_eq, Multiset.coe_nil] using congrArg
        (fun t : List I ↦ (t : Multiset I)) h
    simpa using congrArg Multiset.toFinsupp e
  refine ⟨I, deg, E, by simp [deg, h0], ?_, ?_, ?_, ?_, ?_, hfiltration⟩
  · intro α hα

    cases h : word α with
    | nil => exact (hword α hα h).elim
    | cons i xs =>
        simpa only [deg, h, List.map_cons, List.sum_cons, Complex.add_re] using
          add_pos_of_pos_of_nonneg (hβ i) (list_weight_nonneg w hβ xs)
  · intro v
    simpa only [Finsupp.toMultiset_zero, Multiset.sort_zero, pbwMonomial_nil, one_smul] using hE 0 v
  · have hle : Q.l ≤ Q.oppositeParabolic :=
      show Q.l.toSubmodule ≤ Q.l.toSubmodule ⊔ Q.oppositeRadical.toSubmodule from le_sup_left
    let T' : Q.oppositeParabolic := LieSubalgebra.inclusion hle Q.gradingInLevi
    have hp : Q.oppositeLeviProjection T' = Q.gradingInLevi :=
      Q.oppositeLeviProjection_apply T' Q.gradingInLevi 0 (by simp [T'])
    have hj (v : V) : ι (Q.grading : 𝔤) • j v = s • j v := by
      have e := compactLieInducedGenerator_intertwines Q.oppositeParabolic d T' v
      change ι (Q.grading : 𝔤) • j v = j (σ (Q.oppositeLeviProjection T') v) at e
      rw [hp, hs v, map_smul] at e
      exact e
    have hbr (i : I) : ⁅(Q.grading : 𝔤), (b i : 𝔤)⁆ = w i • (b i : 𝔤) :=
      IsKilling.lie_eq_smul_of_mem_rootSpace (hb i) Q.grading
    intro m α
    rw [← E.symm_apply_apply m]
    induction E m using Finsupp.induction_linear with
    | zero => simp
    | add f f' h h' =>
        simpa only [map_add, smul_add, Finsupp.add_apply] using congrArg₂ (· + ·) h h'
    | single γ v =>
        change E (ι (Q.grading : 𝔤) • E.symm (Finsupp.single γ v)) α =
          (s + deg α) • E (E.symm (Finsupp.single γ v)) α
        have hinv : E.symm (Finsupp.single γ v) =
            pbwMonomial ℂ 𝔤 (fun i ↦ (b i : 𝔤)) (word γ) • j v := by
          apply E.injective
          rw [E.apply_symm_apply, hE]
        rw [hinv, enveloping_word_smul_eigenvalue _ _ _ s w (hj v) hbr,
          map_smul, Finsupp.smul_apply, hE]
        by_cases h : γ = α
        · subst γ
          rfl
        · simp [Finsupp.single_eq_of_ne' h]

  · intro α hα v
    refine ⟨(word α).map b, by simpa using hword α hα, ?_⟩
    have hprod (xs : List I) :
        (((xs.map b).map fun x : Q.u ↦ ι (x : 𝔤))).prod =
          pbwMonomial ℂ 𝔤 (fun i ↦ (b i : 𝔤)) xs := by
      induction xs with
      | nil => rfl
      | cons i xs ih => simp only [List.map_cons, List.prod_cons, pbwMonomial_cons, ih]
    rw [hprod]
    exact hE α v
  · intro bound
    let _ : Finite I := Module.Finite.finite_basis b
    let _ : Fintype I := Fintype.ofFinite _
    refine (finite_weightBoundedExponents (fun i ↦ (w i).re) hβ bound).subset ?_
    intro α hα
    let weight : Multiset I →+ ℂ :=
      Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom w)
    have hsingle (i : I) : weight ({i} : Multiset I) = w i := by
      simp only [weight, AddMonoidHom.comp_apply, Multiset.coe_mapAddMonoidHom,
        Multiset.coe_sumAddMonoidHom, Multiset.map_singleton, Multiset.sum_singleton]
    have hd' : deg α = ∑ i, α i • w i := by
      calc
        deg α = weight (word α : Multiset I) := rfl
        _ = weight α.toMultiset := congrArg weight (Multiset.sort_eq _ _)
        _ = α.sum (fun i n ↦ n • w i) := by
          simp only [Finsupp.toMultiset_apply, Finsupp.sum, map_sum, map_nsmul, hsingle]
        _ = ∑ i, α i • w i := Finsupp.sum_fintype α _ (fun i ↦ zero_nsmul (w i))
    have hd : (deg α).re = ∑ i, (α i : ℝ) * (w i).re := by
      rw [hd', Complex.re_sum]
      simp only [nsmul_eq_mul, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    change ∑ i, (α i : ℝ) * (w i).re ≤ bound
    exact hd ▸ hα

/-- The grading diagonalizes the PBW coordinates of opposite induction. -/
theorem exists_oppositeInducedGradingCoordinates
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V) (s : ℂ)
    (hs : ∀ v, σ Q.gradingInLevi v = s • v) :
    let d := σ.comp Q.oppositeLeviProjection
    ∃ (I : Type g) (deg : (I →₀ ℕ) → ℂ)
      (E : compactLieInducedModule Q.oppositeParabolic d ≃ₗ[ℂ] ((I →₀ ℕ) →₀ V)),
      deg 0 = 0 ∧ (∀ α ≠ 0, 0 < (deg α).re) ∧
      (∀ v, E (compactLieInducedGenerator Q.oppositeParabolic d v) = Finsupp.single 0 v) ∧
      (∀ m α, E (ι (Q.grading : 𝔤) • m) α = (s + deg α) • E m α) ∧
      (∀ α ≠ 0, ∀ v : V, ∃ xs : List Q.u, xs ≠ [] ∧
        E ((xs.map fun x : Q.u ↦ ι (x : 𝔤)).prod • compactLieInducedGenerator Q.oppositeParabolic d v) =
          Finsupp.single α v) := by
  obtain ⟨I, deg, E, h0, hpos, hj, hdiag, hwords, _, _⟩ :=
    Q.exists_oppositeInducedGradingCoordinates_locallyFinite σ s hs
  exact ⟨I, deg, E, h0, hpos, hj, hdiag, hwords⟩

/-- In opposite enveloping induction, the grading element acts diagonally on
Poincaré–Birkhoff–Witt coordinates. Its lowest eigenspace is the degree-zero
coordinate space, and every nonzero monomial has positive real shift. -/
theorem exists_oppositeInducedGrading
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V) (s : ℂ)
    (hs : ∀ v, σ Q.gradingInLevi v = s • v) :
    let d := σ.comp Q.oppositeLeviProjection
    ∃ (I : Type g) (deg : (I →₀ ℕ) → ℂ)
      (E : compactLieInducedModule Q.oppositeParabolic d ≃ₗ[ℂ] ((I →₀ ℕ) →₀ V)),
      deg 0 = 0 ∧ (∀ α ≠ 0, 0 < (deg α).re) ∧
      (∀ v, E (compactLieInducedGenerator Q.oppositeParabolic d v) = Finsupp.single 0 v) ∧
      (∀ m α, E (ι (Q.grading : 𝔤) • m) α = (s + deg α) • E m α) := by
  obtain ⟨I, deg, E, hzero, hpos, hj, hdiag, _⟩ := Q.exists_oppositeInducedGradingCoordinates σ s hs
  exact ⟨I, deg, E, hzero, hpos, hj, hdiag⟩

/-- The inducing map identifies its source with the grading eigenspace
of eigenvalue `s`. -/
theorem oppositeInduced_grading_eq_iff
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V) (s : ℂ)
    (hs : ∀ v, σ Q.gradingInLevi v = s • v) :
    let d := σ.comp Q.oppositeLeviProjection
    ∀ m : compactLieInducedModule Q.oppositeParabolic d,
      ι (Q.grading : 𝔤) • m = s • m ↔
        m ∈ (compactLieInducedGenerator Q.oppositeParabolic d).range := by
  classical
  obtain ⟨I, deg, E, hzero, hpos, hj, hdiag⟩ := Q.exists_oppositeInducedGrading σ s hs
  dsimp only
  intro m
  constructor
  · intro hm
    refine ⟨E m 0, E.injective ?_⟩
    rw [hj]
    apply Finsupp.ext
    intro α
    by_cases hα : α = 0
    · subst α
      rw [Finsupp.single_eq_same]
    · have he := congrArg (fun n ↦ E n α) hm
      change E (ι (Q.grading : 𝔤) • m) α = E (s • m) α at he
      rw [hdiag, map_smul, Finsupp.smul_apply] at he
      have hz : deg α • E m α = 0 := by
        rw [add_smul] at he
        exact add_left_cancel (he.trans (add_zero _).symm)
      have hd : deg α ≠ 0 := by
        intro hd
        simpa [hd] using hpos α hα
      simp only [Finsupp.single_eq_of_ne hα, (smul_eq_zero.mp hz).resolve_left hd]
  · rintro ⟨v, rfl⟩
    apply E.injective
    apply Finsupp.ext
    intro α
    rw [hdiag, map_smul, Finsupp.smul_apply, hj]
    by_cases hα : α = 0
    · subst α
      rw [hzero, add_zero]
    · rw [Finsupp.single_eq_of_ne hα, smul_zero, smul_zero]

end ClassicalFPP.ProperThetaStableParabolic
