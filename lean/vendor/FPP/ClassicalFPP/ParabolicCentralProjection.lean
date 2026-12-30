import ClassicalFPP.ParabolicComparison
import ClassicalFPP.ParabolicDeterminantTwist
import ClassicalFPP.ParabolicConjugation
import ClassicalFPP.RetainedLieResults
import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.OneSidedHarishChandraProjection

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace ClassicalFPP.ParabolicPBW

attribute [local instance 100] LieRing.ofAssociativeRing

/- The weighted PBW argument is the relative version of the one-sided
Cartan congruence in OneSidedHarishChandraProjection. The zero grading
space is the Levi, and the grading element need not be regular. -/

private theorem commutator_mul_eigen
    {A : Type*} [Ring A] [Algebra ℂ A]
    (H x y : A) (a b : ℂ) (hx : ⁅H, x⁆ = a • x) (hy : ⁅H, y⁆ = b • y) :
    ⁅H, x * y⁆ = (a + b) • (x * y) := by
  have hmul : ⁅H, x * y⁆ = ⁅H, x⁆ * y + x * ⁅H, y⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  rw [hmul, hx, hy, smul_mul_assoc, mul_smul_comm, add_smul]

private theorem pbwMonomial_lie_eigen
    {g I : Type*} [LieRing g] [LieAlgebra ℂ g]
    (H : g) (e : I → g) (a : I → ℂ)
    (he : ∀ i, ⁅H, e i⁆ = a i • e i) (word : List I) :
    ⁅UniversalEnvelopingAlgebra.ι ℂ H, pbwMonomial ℂ g e word⁆ =
      (word.map a).sum • pbwMonomial ℂ g e word := by
  induction word with
  | nil => simp [pbwMonomial_nil, Ring.lie_def]
  | cons i word ih =>
      rw [pbwMonomial_cons, List.map_cons, List.sum_cons]
      apply commutator_mul_eigen
      · rw [← (UniversalEnvelopingAlgebra.ι ℂ).map_lie, he, map_smul]
      · exact ih

private theorem basis_coordinate_zero_of_eigenvalue
    {A I : Type*} [Ring A] [Algebra ℂ A]
    (b : Module.Basis I ℂ A) (H : A) (a : I → ℂ)
    (hb : ∀ i, ⁅H, b i⁆ = a i • b i)
    (v : A) (z : ℂ) (hz : ⁅H, v⁆ = z • v) (i : I) (hi : a i ≠ z) :
    b.repr v i = 0 := by
  classical
  let D : A →ₗ[ℂ] A := LieAlgebra.ad ℂ A H
  have heq : (b.coord i).comp D = a i • b.coord i := by
    apply b.ext
    intro j
    change b.repr ⁅H, b j⁆ i = a i • b.repr (b j) i
    rw [hb, map_smul]
    by_cases hij : j = i
    · subst j
      rfl
    · simp [Module.Basis.repr_self, Ne.symm hij]
  have he := LinearMap.congr_fun heq v
  change b.repr ⁅H, v⁆ i = a i * b.repr v i at he
  rw [hz, map_smul, Finsupp.smul_apply, smul_eq_mul] at he
  have hzero : (a i - z) * b.repr v i = 0 := by
    rw [sub_mul, he, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hi)

/-- Every nonzero eigenvector in a finite PBW step has eigenvalue equal to a
sum of at most that many eigenvalues on the original Lie algebra. -/
theorem pbwFiltration_eigenvalue_eq_sum
    {g I : Type*} [LieRing g] [LieAlgebra ℂ g] [LinearOrder I]
    (H : g) (b : Module.Basis I ℂ g) (a : I → ℂ)
    (hb : ∀ i, ⁅H, b i⁆ = a i • b i) {k : ℕ}
    (v : UniversalEnvelopingAlgebra ℂ g) (hv : v ∈ pbwFiltration ℂ g k)
    (hv₀ : v ≠ 0) (z : ℂ) (hz : ⁅UniversalEnvelopingAlgebra.ι ℂ H, v⁆ = z • v) :
    ∃ word : List I, word.length ≤ k ∧ z = (word.map a).sum := by
  classical
  let word (m : I →₀ ℕ) := m.toMultiset.sort (· ≤ ·)
  let degree (m : I →₀ ℕ) := ((word m).map a).sum
  have hB (m : I →₀ ℕ) : ⁅UniversalEnvelopingAlgebra.ι ℂ H, b.pbwBasis m⁆ =
      degree m • b.pbwBasis m := by
    rw [Module.Basis.pbwBasis_apply]
    exact pbwMonomial_lie_eigen H b a hb _
  have hs : (b.pbwBasis.repr v).support.Nonempty := by
    by_contra hs
    exact hv₀ (b.pbwBasis.repr.injective (by
      rw [map_zero]
      exact Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hs)))
  obtain ⟨m, hm⟩ := hs
  have hdegree := b.mem_pbwFiltration_iff_pbwBasis_repr.mp hv m hm
  refine ⟨word m, ?_, ?_⟩
  · simpa only [word, Multiset.length_sort, Finsupp.card_toMultiset_eq_degree] using hdegree
  · by_contra hn
    exact (Finsupp.mem_support_iff.mp hm)
      (basis_coordinate_zero_of_eigenvalue b.pbwBasis _ degree hB v z hz m (Ne.symm hn))

/-- Root vectors span a Lie subalgebra which is a sum of root spaces. -/
theorem root_vectors_span_subalgebra
    {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    (h C : LieSubalgebra ℂ g) [LieRing.IsNilpotent h]
    (s : Set (Module.Dual ℂ h))
    (hC : C.toSubmodule =
      ⨆ a : Module.Dual ℂ h, ⨆ (_ : a ∈ s), (rootSpace h (a : h → ℂ)).toSubmodule) :
    ⊤ ≤ Submodule.span ℂ {x : C | ∃ a ∈ s, (x : g) ∈ rootSpace h (a : h → ℂ)} := by
  let T := Submodule.span ℂ {x : C | ∃ a ∈ s, (x : g) ∈ rootSpace h (a : h → ℂ)}
  have hle : C.toSubmodule ≤ T.map C.toSubmodule.subtype := by
    conv_lhs => rw [hC]
    refine iSup_le fun a ↦ iSup_le fun ha ↦ ?_
    intro x hx
    have hxC : x ∈ C := by
      change x ∈ C.toSubmodule
      rw [hC]
      have hinc : (rootSpace h (a : h → ℂ)).toSubmodule ≤
          ⨆ b : Module.Dual ℂ h, ⨆ (_ : b ∈ s),
            (rootSpace h (b : h → ℂ)).toSubmodule :=
        le_iSup_of_le a (le_iSup_of_le ha le_rfl)
      exact hinc hx
    exact ⟨⟨x, hxC⟩, Submodule.subset_span ⟨a, ha, hx⟩, rfl⟩
  intro x _
  obtain ⟨y, hy, he⟩ := hle x.property
  have hyx : y = x := Subtype.ext he
  exact hyx ▸ hy

private theorem real_list_sum_nonpos {I : Type*} (a : I → ℝ)
    (word : List I) (ha : ∀ i ∈ word, a i ≤ 0) : (word.map a).sum ≤ 0 := by
  induction word with
  | nil => simp
  | cons i word ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonpos (ha i (by simp)) (ih fun j hj ↦ ha j (by simp [hj]))

private theorem real_list_sum_zero_of_nonpos {I : Type*} (a : I → ℝ)
    (word : List I) (ha : ∀ i ∈ word, a i ≤ 0) (hs : (word.map a).sum = 0) :
    ∀ i ∈ word, a i = 0 := by
  induction word with
  | nil => simp
  | cons i word ih =>
      have hi : a i ≤ 0 := ha i (by simp)
      have ht : (word.map a).sum ≤ 0 :=
        real_list_sum_nonpos a word (fun j hj ↦ ha j (by simp [hj]))
      simp only [List.map_cons, List.sum_cons] at hs
      have he : a i = 0 := by linarith
      have htail : (word.map a).sum = 0 := by linarith
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact he
      · exact ih (fun j hj ↦ ha j (by simp [hj])) htail j hj

private theorem complex_re_list_sum {I : Type*} (a : I → ℂ) (word : List I) :
    ((word.map a).sum).re = (word.map fun i ↦ (a i).re).sum := by
  induction word with
  | nil => simp
  | cons i word ih => simp only [List.map_cons, List.sum_cons, Complex.add_re, ih]

private theorem pbwMonomial_mem_enveloping_range
    {g I : Type*} [LieRing g] [LieAlgebra ℂ g]
    (h : LieSubalgebra ℂ g) (e : I → g) (word : List I)
    (he : ∀ i ∈ word, e i ∈ h) :
    pbwMonomial ℂ g e word ∈ (UniversalEnvelopingAlgebra.lift ℂ
      ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl)).range := by
  induction word with
  | nil => rw [pbwMonomial_nil]; exact Subalgebra.one_mem _
  | cons i word ih =>
      rw [pbwMonomial_cons]
      apply Subalgebra.mul_mem
      · refine ⟨UniversalEnvelopingAlgebra.ι ℂ (⟨e i, he i (by simp)⟩ : h), ?_⟩
        change UniversalEnvelopingAlgebra.lift ℂ
          ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl)
            (UniversalEnvelopingAlgebra.ι ℂ (⟨e i, he i (by simp)⟩ : h)) = _
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]
        rfl
      · exact ih fun j hj ↦ he j (by simp [hj])

theorem gradingCentralizer_mem_levi_sup_positive_of_weighted_bases
    {g I J : Type*} [LieRing g] [LieAlgebra ℂ g] [LinearOrder I] [LinearOrder J]
    (p C h : LieSubalgebra ℂ g) (hc : IsCompl p.toSubmodule C.toSubmodule)
    (bp : Module.Basis I ℂ p) (bc : Module.Basis J ℂ C)
    (H : g) (ap : I → ℂ) (ac : J → ℂ)
    (hp : ∀ i, ⁅H, (bp i : g)⁆ = ap i • (bp i : g))
    (hC : ∀ j, ⁅H, (bc j : g)⁆ = ac j • (bc j : g))
    (hCre : ∀ j, (ac j).re ≤ 0)
    (hCzero : ∀ j, (ac j).re = 0 → (bc j : g) ∈ h)
    (z : UniversalEnvelopingAlgebra ℂ g)
    (hz : Commute (UniversalEnvelopingAlgebra.ι ℂ H) z) :
    let i := UniversalEnvelopingAlgebra.lift ℂ
      ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl)
    let P := Submodule.span ℂ {u : UniversalEnvelopingAlgebra ℂ g |
      ∃ (X : p) (v : UniversalEnvelopingAlgebra ℂ g),
        u = UniversalEnvelopingAlgebra.ι ℂ (X : g) * v};
    (z : UniversalEnvelopingAlgebra ℂ g) ∈ i.toLinearMap.range ⊔ P := by
  classical
  dsimp only
  let B := LieSubalgebra.relativePBWBasis C hc bp bc
  let a (t : (I →₀ ℕ) × (J →₀ ℕ)) : ℂ :=
    ((t.1.toMultiset.sort (· ≤ ·)).map ap).sum +
      ((t.2.toMultiset.sort (· ≤ ·)).map ac).sum
  have hB (t) : ⁅UniversalEnvelopingAlgebra.ι ℂ H, B t⁆ = a t • B t := by
    rcases t with ⟨α, β⟩
    dsimp only [B, a]
    rw [LieSubalgebra.relativePBWBasis_apply, Module.Basis.pbwBasis_apply,
      map_pbwMonomial]
    exact commutator_mul_eigen _ _ _ _ _
      (pbwMonomial_lie_eigen H (fun i ↦ (bp i : g)) ap hp _)
      (pbwMonomial_lie_eigen H (fun j ↦ (bc j : g)) ac hC _)
  rw [← B.linearCombination_repr (z : UniversalEnvelopingAlgebra ℂ g),
    Finsupp.linearCombination_apply, Finsupp.sum]
  apply Submodule.sum_mem
  intro t ht
  by_cases hcoef : B.repr (z : UniversalEnvelopingAlgebra ℂ g) t = 0
  · simp [hcoef]
  apply Submodule.smul_mem
  have hat : a t = 0 := by
    by_contra ha
    exact hcoef (basis_coordinate_zero_of_eigenvalue B _ a hB z 0
      (by rw [Ring.lie_def, hz.eq, sub_self, zero_smul]) t ha)
  rcases t with ⟨α, β⟩
  by_cases hα : α = 0
  · have hsum : (((β.toMultiset.sort (· ≤ ·)).map ac).sum).re = 0 := by
      simpa [a, hα, Finsupp.toMultiset_zero] using congrArg Complex.re hat
    have hall : ∀ j ∈ β.toMultiset.sort (· ≤ ·), (bc j : g) ∈ h := by
      intro j hj
      apply hCzero j
      exact real_list_sum_zero_of_nonpos (fun j ↦ (ac j).re) _
        (fun j _ ↦ hCre j) ((complex_re_list_sum ac _).symm.trans hsum) j hj
    apply Submodule.mem_sup_left
    dsimp only [B]
    rw [LieSubalgebra.relativePBWBasis_apply, hα, Finsupp.toMultiset_zero,
      Multiset.sort_zero, pbwMonomial_nil, one_mul,
      Module.Basis.pbwBasis_apply, map_pbwMonomial]
    exact pbwMonomial_mem_enveloping_range h _ _ hall
  · have hword : α.toMultiset.sort (· ≤ ·) ≠ [] := by
      intro he
      have hm : α.toMultiset = 0 := by
        simpa only [he, Multiset.coe_nil] using
          (Multiset.sort_eq α.toMultiset (· ≤ ·)).symm
      have hf := congrArg Multiset.toFinsupp hm
      exact hα (by simpa only [Finsupp.toMultiset_toFinsupp,
        Multiset.toFinsupp_zero] using hf)
    obtain ⟨j, word, hw⟩ := List.exists_cons_of_ne_nil hword
    apply Submodule.mem_sup_right
    apply Submodule.subset_span
    dsimp only [B]
    rw [LieSubalgebra.relativePBWBasis_apply, hw, pbwMonomial_cons, mul_assoc]
    exact ⟨bp j, _, rfl⟩

/-- The central-element case of the weighted PBW calculation. -/
theorem central_mem_levi_sup_positive_of_weighted_bases
    {g I J : Type*} [LieRing g] [LieAlgebra ℂ g] [LinearOrder I] [LinearOrder J]
    (p C h : LieSubalgebra ℂ g) (hc : IsCompl p.toSubmodule C.toSubmodule)
    (bp : Module.Basis I ℂ p) (bc : Module.Basis J ℂ C)
    (H : g) (ap : I → ℂ) (ac : J → ℂ)
    (hp : ∀ i, ⁅H, (bp i : g)⁆ = ap i • (bp i : g))
    (hC : ∀ j, ⁅H, (bc j : g)⁆ = ac j • (bc j : g))
    (hCre : ∀ j, (ac j).re ≤ 0)
    (hCzero : ∀ j, (ac j).re = 0 → (bc j : g) ∈ h)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)) :
    let i := UniversalEnvelopingAlgebra.lift ℂ
      ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl)
    let P := Submodule.span ℂ {u : UniversalEnvelopingAlgebra ℂ g |
      ∃ (X : p) (v : UniversalEnvelopingAlgebra ℂ g),
        u = UniversalEnvelopingAlgebra.ι ℂ (X : g) * v};
    (z : UniversalEnvelopingAlgebra ℂ g) ∈ i.toLinearMap.range ⊔ P :=
  gradingCentralizer_mem_levi_sup_positive_of_weighted_bases p C h hc bp bc H ap ac
    hp hC hCre hCzero z.val (Subalgebra.mem_center_iff.mp z.property _)

private theorem gradingCentralizer_mem_levi_sup_positive
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h) (l : LieSubalgebra ℂ g)
    (hlevi : ∀ a : Module.Dual ℂ h, (a H).re = 0 →
      (rootSpace h (a : h → ℂ)).toSubmodule ≤ l.toSubmodule)
    (z : UniversalEnvelopingAlgebra ℂ g)
    (hz : Commute (UniversalEnvelopingAlgebra.ι ℂ (H : g)) z) :
    let i := UniversalEnvelopingAlgebra.lift ℂ
      ((UniversalEnvelopingAlgebra.ι ℂ).comp l.incl)
    let P := Submodule.span ℂ {u : UniversalEnvelopingAlgebra ℂ g |
      ∃ (X : positiveRootSubalgebra h H) (v : UniversalEnvelopingAlgebra ℂ g),
        u = UniversalEnvelopingAlgebra.ι ℂ (X : g) * v};
    (z : UniversalEnvelopingAlgebra ℂ g) ∈ i.toLinearMap.range ⊔ P := by
  classical
  let p := positiveRootSubalgebra h H
  let C := nonnegativeRootSubalgebra h (-H)
  let sp : Set p := {x | ∃ a : Module.Dual ℂ h,
    0 < (a H).re ∧ (x : g) ∈ rootSpace h (a : h → ℂ)}
  let sc : Set C := {x | ∃ a : Module.Dual ℂ h,
    (a H).re ≤ 0 ∧ (x : g) ∈ rootSpace h (a : h → ℂ)}
  have hsp : ⊤ ≤ Submodule.span ℂ sp :=
    root_vectors_span_subalgebra h p {a | 0 < (a H).re} (by
      simp only [p, positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule,
        Set.mem_ofPred_eq])
  have hsc : ⊤ ≤ Submodule.span ℂ sc :=
    root_vectors_span_subalgebra h C {a | (a H).re ≤ 0} (by
      simp only [C, nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule,
        Set.mem_ofPred_eq, map_neg, Complex.neg_re, neg_nonneg])
  let I := ↥((linearIndepOn_empty ℂ (id : p → p)).extend (Set.empty_subset sp))
  let J := ↥((linearIndepOn_empty ℂ (id : C → C)).extend (Set.empty_subset sc))
  let bp : Module.Basis I ℂ p := Module.Basis.ofSpan hsp
  let bc : Module.Basis J ℂ C := Module.Basis.ofSpan hsc
  have hbp (i : I) : ∃ a : Module.Dual ℂ h,
      0 < (a H).re ∧ (bp i : g) ∈ rootSpace h (a : h → ℂ) :=
    Module.Basis.ofSpan_subset hsp (Set.mem_range_self i)
  have hbc (j : J) : ∃ a : Module.Dual ℂ h,
      (a H).re ≤ 0 ∧ (bc j : g) ∈ rootSpace h (a : h → ℂ) :=
    Module.Basis.ofSpan_subset hsc (Set.mem_range_self j)
  choose ap hap hbp using hbp
  choose ac hac hbc using hbc
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let : LinearOrder J := IsWellOrder.linearOrder WellOrderingRel
  have hp (i : I) : ⁅(H : g), (bp i : g)⁆ = ap i H • (bp i : g) :=
    LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (hbp i) H
  have hC (j : J) : ⁅(H : g), (bc j : g)⁆ = ac j H • (bc j : g) :=
    LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (hbc j) H
  have hCzero (j : J) (hj : (ac j H).re = 0) : (bc j : g) ∈ l :=
    hlevi (ac j) hj (hbc j)
  exact gradingCentralizer_mem_levi_sup_positive_of_weighted_bases p C l
    (isCompl_positive_nonpositive_rootSubalgebra h H) bp bc (H : g)
      (fun i ↦ ap i H) (fun j ↦ ac j H) hp hC hac hCzero z hz

section Parabolic

open scoped TensorProduct

universe a g

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "Z" => Subalgebra.center ℂ (U 𝔤)

private theorem zeroGrade_rootSpace_le_levi (c : Module.Dual ℂ Q.C.h)
    (hc : (c Q.grading).re = 0) :
    (rootSpace Q.C.h (c : Q.C.h → ℂ)).toSubmodule ≤ Q.l.toSubmodule := by
  by_cases hc0 : c = 0
  · subst c
    change (rootSpace Q.C.h (0 : Q.C.h → ℂ)).toSubmodule ≤ Q.l.toSubmodule
    rw [rootSpace_zero_eq]
    exact Q.cartan_le_levi
  by_cases hs : rootSpace Q.C.h (c : Q.C.h → ℂ) = ⊥
  · rw [hs, LieSubmodule.bot_toSubmodule]
    exact bot_le
  let w : Weight ℂ Q.C.h 𝔤 := ⟨c, hs⟩
  have hw : w.IsNonZero := fun h ↦ hc0 (DFunLike.coe_injective h)
  let β : Q.C.h.root := ⟨w, by simpa [LieSubalgebra.root] using hw⟩
  rw [Q.levi_space]
  have hi : (rootSpace Q.C.h (c : Q.C.h → ℂ)).toSubmodule ≤
      ⨆ α : Q.C.h.root, ⨆ (_ : (α.1 Q.grading).re = 0),
        (rootSpace Q.C.h (α.1 : Q.C.h → ℂ)).toSubmodule :=
    le_iSup_of_le β (le_iSup_of_le hc le_rfl)
  exact le_sup_of_le_right hi

/-- A central enveloping element is a Levi enveloping element modulo the
right ideal generated by the positive nilradical. -/
theorem center_mem_levi_sup_radical (z : Z) :
    (z : U 𝔤) ∈ (inc Q.l.incl).toLinearMap.range ⊔
      Submodule.span ℂ {v : U 𝔤 | ∃ (x : Q.u) (w : U 𝔤), v = ι (x : 𝔤) * w} :=
  gradingCentralizer_mem_levi_sup_positive Q.C.h Q.grading Q.l (zeroGrade_rootSpace_le_levi Q)
    z.val (Subalgebra.mem_center_iff.mp z.property _)

/-- The right ideal generated by the image of the positive nilradical. -/
abbrev radicalRightIdeal : Submodule ℂ (U 𝔤) :=
  Submodule.span ℂ {v : U 𝔤 | ∃ (x : Q.u) (w : U 𝔤), v = ι (x : 𝔤) * w}

private theorem radicalRightIdeal_mul {v : U 𝔤} (hv : v ∈ radicalRightIdeal Q) (w : U 𝔤) :
    v * w ∈ radicalRightIdeal Q := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨x, a, rfl⟩
    exact Submodule.subset_span ⟨x, a * w, mul_assoc _ _ _⟩
  · rw [zero_mul]
    exact (radicalRightIdeal Q).zero_mem
  · intro a b _ _ ha hb
    rw [add_mul]
    exact (radicalRightIdeal Q).add_mem ha hb
  · intro r a _ ha
    rw [smul_mul_assoc]
    exact (radicalRightIdeal Q).smul_mem r ha

private theorem projection_kills_radicalRightIdeal {v : U 𝔤}
    (hv : v ∈ radicalRightIdeal Q) : Q.envelopingProjection v = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨x, w, rfl⟩
    let xq : Q.q := ⟨x.val, Q.radical_le_parabolic x.property⟩
    have hx : Q.projection xq = 0 := (Q.projection_kernel xq).2 x.property
    have he : inc Q.q.incl (ι xq) = ι (x : 𝔤) :=
      TauCeti.UniversalEnvelopingAlgebra.map_ι ℂ Q.q.incl xq
    rw [← he, projection_left, TauCeti.UniversalEnvelopingAlgebra.map_ι, hx, map_zero, zero_mul]
  · exact map_zero _
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro r a _ ha
    rw [map_smul, ha, smul_zero]

private theorem projection_left_levi (a : U Q.l) (w : U 𝔤) :
    Q.envelopingProjection (inc Q.l.incl a * w) = a * Q.envelopingProjection w := by
  let j := LieSubalgebra.inclusion Q.levi_le_parabolic
  have hi : (inc Q.q.incl).comp (inc j) = inc Q.l.incl :=
    TauCeti.UniversalEnvelopingAlgebra.map_incl_comp_map_inclusion ℂ Q.levi_le_parabolic
  have hr : (inc Q.projection).comp (inc j) = AlgHom.id ℂ (U Q.l) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro x
    change inc Q.projection (inc j (ι x)) = ι x
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, TauCeti.UniversalEnvelopingAlgebra.map_ι,
      Q.projection_levis]
  rw [← DFunLike.congr_fun hi a, AlgHom.comp_apply, projection_left]
  exact congrArg (fun z : U Q.l ↦ z * Q.envelopingProjection w) (DFunLike.congr_fun hr a)

/-- The relative PBW projection restricts to the identity on the
enveloping algebra of the Levi. -/
theorem envelopingProjection_levi_inclusion (a : U Q.l) :
    Q.envelopingProjection (inc Q.l.incl a) = a := by
  simpa only [mul_one, projection_one] using projection_left_levi Q a 1

/-- On the grading centralizer the relative projection gives a representative
modulo the right ideal generated by the positive nilradical. -/
theorem gradingCentralizer_projection_congruence (z : U 𝔤)
    (hz₀ : Commute (ι (Q.grading : 𝔤)) z) :
    z - inc Q.l.incl (Q.envelopingProjection z) ∈ radicalRightIdeal Q := by
  have hz' := gradingCentralizer_mem_levi_sup_positive Q.C.h Q.grading Q.l
    (zeroGrade_rootSpace_le_levi Q) z hz₀
  obtain ⟨a, ⟨u, rfl⟩, v, hv, hz⟩ := Submodule.mem_sup.mp hz'
  change inc Q.l.incl u + v = z at hz
  have ha : Q.envelopingProjection (inc Q.l.incl u) = u := by
    simpa only [mul_one, projection_one] using projection_left_levi Q u 1
  have he : Q.envelopingProjection z = u := by
    rw [← hz, map_add, ha, projection_kills_radicalRightIdeal Q hv, add_zero]
  rw [he, ← hz, add_sub_cancel_left]
  exact hv

/-- The relative projection on the ambient enveloping centre. -/
theorem central_projection_congruence (z : Z) :
    (z : U 𝔤) - inc Q.l.incl (Q.envelopingProjection z.val) ∈ radicalRightIdeal Q :=
  gradingCentralizer_projection_congruence Q z.val (Subalgebra.mem_center_iff.mp z.property _)

/-- The relative projection is multiplicative on the grading centralizer. -/
theorem gradingCentralizer_projection_mul (z w : U 𝔤)
    (hz : Commute (ι (Q.grading : 𝔤)) z) :
    Q.envelopingProjection (z * w) = Q.envelopingProjection z * Q.envelopingProjection w := by
  have h := projection_kills_radicalRightIdeal Q
    (radicalRightIdeal_mul Q (gradingCentralizer_projection_congruence Q z hz) w)
  rw [sub_mul, map_sub, projection_left_levi, sub_eq_zero] at h
  exact h

/-- The relative projection commutes with the Levi adjoint action. -/
theorem projection_commutator_levi (x : Q.l) (z : U 𝔤) :
    Q.envelopingProjection (ι (x : 𝔤) * z - z * ι (x : 𝔤)) =
      ι x * Q.envelopingProjection z - Q.envelopingProjection z * ι x := by
  rw [map_sub, projection_right_levi Q.isCompl_parabolic_oppositeRadical Q.projection
    Q.levi_le_parabolic Q.projection_levis Q.lie_mem_oppositeRadical]
  have hl := projection_left_levi Q (ι x) z
  rw [TauCeti.UniversalEnvelopingAlgebra.map_ι] at hl
  change Q.envelopingProjection (ι (x : 𝔤) * z) - Q.envelopingProjection z * ι x = _
  exact congrArg (fun w ↦ w - Q.envelopingProjection z * ι x) hl

private theorem central_projection_mem_center (z : Z) :
    Q.envelopingProjection z.val ∈ Subalgebra.center ℂ (U Q.l) := by
  rw [Subalgebra.mem_center_iff]
  intro w
  induction w using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | «ι» x =>
    have ha := projection_left_levi Q (ι x) z.val
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι] at ha
    have hb := projection_right_levi Q.isCompl_parabolic_oppositeRadical Q.projection
      Q.levi_le_parabolic Q.projection_levis Q.lie_mem_oppositeRadical x z.val
    rw [← ha, ← hb]
    exact congrArg Q.envelopingProjection (Subalgebra.mem_center_iff.mp z.property (ι (x : 𝔤)))
  | algebraMap c => exact Algebra.commutes c _
  | add x y hx hy => rw [add_mul, mul_add, hx, hy]
  | mul x y hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

/-- The relative opposite Harish–Chandra projection from the ambient center to the Levi center. -/
def centralProjection : Z →ₐ[ℂ] Subalgebra.center ℂ (U Q.l) where
  toFun z := ⟨Q.envelopingProjection z.val, central_projection_mem_center Q z⟩
  map_one' := Subtype.ext (projection_one _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' z w := Subtype.ext (map_add Q.envelopingProjection z.val w.val)
  map_mul' z w := Subtype.ext (by
    have h := projection_kills_radicalRightIdeal Q
      (radicalRightIdeal_mul Q (central_projection_congruence Q z) w.val)
    rw [sub_mul, map_sub, projection_left_levi] at h
    exact sub_eq_zero.mp h)
  commutes' c := Subtype.ext (by
    change Q.envelopingProjection (algebraMap ℂ (U 𝔤) c) = algebraMap ℂ (U Q.l) c
    rw [Algebra.algebraMap_eq_smul_one, map_smul, projection_one, Algebra.algebraMap_eq_smul_one])

@[simp] theorem centralProjection_coe (z : Z) :
    (centralProjection Q z : U Q.l) = Q.envelopingProjection z.val := rfl


/-- The left ideal generated by the opposite nilradical. -/
abbrev oppositeRadicalLeftIdeal : Submodule ℂ (U 𝔤) :=
  Submodule.span ℂ {v : U 𝔤 | ∃ (x : Q.oppositeRadical) (w : U 𝔤), v = w * ι (x : 𝔤)}

local notation "adj" => complexEnvelopingAdjoint g₀
local notation "c₀" => complexificationConjugation g₀
local notation "j" => inc Q.l.incl

private theorem adjoint_radicalRightIdeal {v : U 𝔤} (hv : v ∈ radicalRightIdeal Q) :
    adj v ∈ oppositeRadicalLeftIdeal Q := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨x, w, rfl⟩
    rw [complexEnvelopingAdjoint_mul, complexEnvelopingAdjoint_ι, ← map_neg]
    exact Submodule.subset_span
      ⟨⟨-c₀ (x : 𝔤), Q.oppositeRadical.neg_mem (Q.conjugation_mem_oppositeRadical x.property)⟩,
        adj w, rfl⟩
  · rw [complexEnvelopingAdjoint_zero]
    exact (oppositeRadicalLeftIdeal Q).zero_mem
  · intro a b _ _ ha hb
    rw [complexEnvelopingAdjoint_add]
    exact (oppositeRadicalLeftIdeal Q).add_mem ha hb
  · intro c a _ ha
    rw [complexEnvelopingAdjoint_smul]
    exact (oppositeRadicalLeftIdeal Q).smul_mem _ ha

private theorem adjoint_levi_range (u : U Q.l) :
    ∃ v : U Q.l, j v = adj (j u) := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | «ι» x =>
    let y : Q.l := ⟨-c₀ (x : 𝔤), Q.l.neg_mem (Q.conjugation_mem_levi x.property)⟩
    refine ⟨ι y, ?_⟩
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, TauCeti.UniversalEnvelopingAlgebra.map_ι,
      complexEnvelopingAdjoint_ι, ← map_neg]
    rfl
  | algebraMap c =>
    refine ⟨algebraMap ℂ (U Q.l) (star c), ?_⟩
    rw [(j).commutes, (j).commutes, complexEnvelopingAdjoint_algebraMap]
    rfl
  | add a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x + y, by rw [map_add, map_add, complexEnvelopingAdjoint_add, hx, hy]⟩
  | mul a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨y * x, by rw [map_mul, map_mul, complexEnvelopingAdjoint_mul, hx, hy]⟩

private theorem projection_kills_oppositeRadicalLeftIdeal {v : U 𝔤}
    (hv : v ∈ oppositeRadicalLeftIdeal Q) : Q.envelopingProjection v = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨x, w, rfl⟩
    exact projection_right_radical_ι Q.isCompl_parabolic_oppositeRadical Q.projection w x
  · exact map_zero _
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro r a _ ha
    rw [map_smul, ha, smul_zero]

/-- The same relative projection represents a central element modulo the
left ideal generated by the opposite nilradical. -/
theorem central_projection_opposite_congruence (z : Z) :
    (z : U 𝔤) - j (Q.envelopingProjection z.val) ∈ oppositeRadicalLeftIdeal Q := by
  let z' : Z := ⟨adj z.val, Subalgebra.mem_center_iff.mpr fun x ↦ by
    have h := congrArg adj ((Subalgebra.mem_center_iff.mp z.property) (adj x))
    simpa only [complexEnvelopingAdjoint_mul, complexEnvelopingAdjoint_involutive] using h.symm⟩
  obtain ⟨a, ⟨u, rfl⟩, b, hb, he⟩ := Submodule.mem_sup.mp (center_mem_levi_sup_radical Q z')
  change j u + b = adj z.val at he
  have he' := congrArg adj he
  rw [complexEnvelopingAdjoint_add, complexEnvelopingAdjoint_involutive] at he'
  obtain ⟨v, hv⟩ := adjoint_levi_range Q u
  rw [← hv] at he'
  have hmem := adjoint_radicalRightIdeal Q hb
  have hπ : Q.envelopingProjection (j v) = v := by
    simpa only [mul_one, projection_one] using projection_left_levi Q v 1
  have hz : Q.envelopingProjection z.val = v := by
    rw [← he', map_add, hπ, projection_kills_oppositeRadicalLeftIdeal Q hmem, add_zero]
  rw [hz, ← he', add_sub_cancel_left]
  exact hmem


end Parabolic
end ClassicalFPP.ParabolicPBW
