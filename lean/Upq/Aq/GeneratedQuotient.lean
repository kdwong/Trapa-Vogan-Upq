import AlgebraicFPP.Symplectic.SplitRowSums
import ClassicalFPP.CompactMultiplicityOneSubquotients
import SharedGK.Subquotients.Subobjects
import ClassicalFPP.PairKernels
import Upq.Aq.BlockWitness
import Upq.Aq.IntegralPairs
import Upq.Aq.RestoreLabels
import Upq.SimpleQuotient

/-! # The excess of the upper row and the shifts of the two rows -/

noncomputable section
open ClassicalFPP CategoryTheory Finset
open scoped Classical
namespace Upq.Aq
variable {p q m n : ℕ} {G : UnitaryPair p q} {H : UnitaryPair p (q+2*m)}
  {X V : Representations.{0} G.pair} {Y : Representations.{0} H.pair}
  {M : ℤ} {L : Multiset ℤ} {D E : Blocks} {d : UnitaryBlockDatum p q}

namespace Blocks
open Angular
variable {h : ℕ} {γ : Weight q} {ν : Fin q → ℝ}

theorem mem_unordered (k : Fin d.length) : d.block k ∈ unordered d :=
  Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨_,rfl⟩)

theorem Saturated.wider (hs : D.Saturated h) {b : UnitaryBlock} (hb : b ∈ D) :
    b.bottomSize ≤ b.topSize := by
  by_contra! ht
  have he : b.twiceContent ∈ D.negatives :=
    Multiset.mem_map.mpr ⟨b,Multiset.mem_filter.mpr ⟨hb,ht⟩,rfl⟩
  rw [hs.none] at he
  exact Multiset.notMem_zero _ he

theorem strict_content (hd : d.IsValid) :
    StrictMono (fun i ↦ (d.block i).twiceContent) := by
  intro i j hij
  have e := hd.2.1 hij
  simp only [UnitaryBlock.content] at e
  exact_mod_cast (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)).mp e

def contribution (k : ℤ) (t : ℤ) : ℤ :=
  if t < k then 1 else if k < t then -1 else 0

theorem imbalance_sum (hs : (unordered d).Saturated h) (a : ℤ) :
    ∑ j, (if (d.block j).bottomSize < (d.block j).topSize then
      contribution a (d.block j).twiceContent else 0) =
        imbalance (staircase h) a := by
  have he := congrArg (fun s : Multiset ℤ ↦ (s.map (contribution a)).sum) hs.full
  simp only [singles,unordered,← Fin.univ_val_map,Multiset.filter_map,← Finset.filter_val,
    Multiset.map_map,steps] at he
  rw [← sum_filter]
  exact he

/-! ## The distinguished compact type in Lemma 21.4 -/

theorem shift_difference (hd : d.IsValid) (hs : (unordered d).Saturated h)
    (k : Fin d.length) :
    d.noncompactShift false k - d.noncompactShift true k =
      ((d.block k).twiceContent : ℝ) := by
  have hh := imbalance_sum hs (d.block k).twiceContent
  rw [imbalance_eq (hs.bound _ (mem_unordered k)).le] at hh
  rw [← hh]
  simp only [UnitaryBlockDatum.noncompactShift,Bool.false_eq_true,if_false,if_true,
    ← sum_sub_distrib]
  push_cast
  apply sum_congr rfl
  intro j _
  have hl := hs.wider (mem_unordered j)
  have hr := (size_diff (hd.1 j)).1
  have e (i l : Fin d.length) :
      (d.block i).twiceContent < (d.block l).twiceContent ↔ i < l :=
    (strict_content hd).lt_iff_lt
  simp only [contribution,e]
  push_cast
  by_cases hc : (d.block j).bottomSize < (d.block j).topSize
  · have h₁ : ((d.block j).topSize:ℝ) = (d.block j).bottomSize + (1:ℝ) := by
      exact_mod_cast (show (d.block j).topSize = (d.block j).bottomSize + 1 by omega)
    rw [if_pos hc,h₁]
    split_ifs <;> first | ring1 | omega
  have he : (d.block j).bottomSize = (d.block j).topSize := by omega
  rw [if_neg hc,he]
  ring

theorem orientation_zero (hs : (unordered d).Saturated h) (k : Fin d.length) :
    (d.block k).orientationOffset = 0 := by
  have he := hs.shapes _ (mem_unordered k)
  unfold UnitaryBlock.IsParallelogram at he
  unfold UnitaryBlock.orientationOffset
  cases h₁ : (d.block k).shape <;> simp_all

theorem lowest_top (hd : d.IsValid) (hs : (unordered d).Saturated h) (i : Fin p) :
    d.lowestWeight.top i = 0 := by
  simp only [UnitaryBlockDatum.lowestWeight,orientation_zero hs,UnitaryBlock.content]
  linarith [SectionFour.LevelRefinement.half_sum_blocks d (d.topBlock i),shift_difference hd hs (d.topBlock i)]

theorem lowest_bottom (hd : d.IsValid) (hs : (unordered d).Saturated h) (i : Fin q) :
    d.lowestWeight.bottom i = ((d.block (d.bottomBlock i)).twiceContent:ℝ) := by
  simp only [UnitaryBlockDatum.lowestWeight,orientation_zero hs,UnitaryBlock.content]
  linarith [SectionFour.LevelRefinement.half_sum_blocks d (d.bottomBlock i),shift_difference hd hs (d.bottomBlock i)]

/-! ## Identification of the paired entries in their dominant order -/

def bottomContents (d : UnitaryBlockDatum p q) : Weight q :=
  fun i ↦ (d.block (d.bottomBlock i)).twiceContent

theorem paired_contents (hd : d.IsValid) (hs : (unordered d).Saturated h) :
    (unordered d).paired.map Prod.fst = univ.val.map (bottomContents d) := by
  rw [paired,Multiset.map_bind]
  apply Multiset.ext.mpr
  intro t
  rw [Multiset.count_bind,unordered,← Fin.univ_val_map,Multiset.map_map,
    Multiset.count_map,← Finset.filter_val,Finset.card_val]
  unfold bottomContents
  rw [← Finset.sum_eq_multiset_sum,
    Layout.fiber_card d.bottomBlock (fun k ↦ t = (d.block k).twiceContent)]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [Function.comp_apply,Multiset.map_map,Multiset.map_const',Finset.card_val,card_univ,Fintype.card_fin,
    Multiset.count_replicate,min_eq_right (hs.wider (mem_unordered k)),hd.2.2.2.1,
    @eq_comm ℤ (d.block k).twiceContent t]

theorem bottom_eq (hd : d.IsValid) (hs : (unordered d).Saturated h)
    (ha : Antitone γ) (he : characters γ ν = (unordered d).paired) :
    bottomContents d = γ := by
  have heq := congrArg (Multiset.map Prod.fst) he
  rw [characters,Multiset.map_map,paired_contents hd hs,Fin.univ_val_map,Fin.univ_val_map,
    Multiset.coe_eq_coe] at heq
  have hp (f : Weight q) (hf : Antitone f) : (List.ofFn f).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_get]
    intro i j hij
    rw [List.get_ofFn,List.get_ofFn]
    exact hf (show i.val ≤ j.val from hij.le)
  have hm : Antitone (bottomContents d) := fun _ _ h ↦
    (strict_content hd).monotone (hd.2.2.2.2.2.1 h)
  exact List.ofFn_injective (List.Perm.eq_of_pairwise' (hp _ hm) (hp _ ha) heq.symm)

theorem prescribed (hd : d.IsValid) (hs : (unordered d).Saturated h)
    (ha : Antitone γ) (he : characters γ ν = (unordered d).paired) :
    d.lowestWeight = lowerType p γ := by
  have hb (j : Fin q) : d.lowestWeight.bottom j = (γ j:ℝ) := by
    rw [lowest_bottom hd hs,← bottom_eq hd hs ha he]
    rfl
  exact congrArg₂ UnitaryWeight.mk (funext (lowest_top hd hs)) (funext hb)

end Blocks

section
/-! ## Generation by a common type of multiplicity one -/

open Representations RationalComodule TauCeti.Comodule
variable {μ : Dominant p q} {B : Representations.{0} G.pair}

/-- Lift the chosen compact type through a subquotient. Its multiplicity
in V is one, so the entire isotypic component belongs to the submodule. -/
theorem lowest_range (ho : G.Occurs X μ) (hm : G.multiplicity V μ = 1)
    {i : B.V →ₗ[ℂ] V.V} {f : B.V →ₗ[ℂ] X.V}
    (hi : B.Intertwines V i) (hf : B.Intertwines X f)
    (ha : Function.Injective i) (hb : Function.Surjective f) :
    G.space V μ ≤ i.range := by
  let := B.coaction
  let := V.coaction
  let := (G.rep μ).action
  obtain ⟨_,hs,_⟩ := compactHom_of_multiplicity_one G.algebraic.linearReductivity
    (ofMap i hi) (ofMap f hf) ha hb (G.rep μ).action ho hm
  apply iSup_le
  intro g
  obtain ⟨b,rfl⟩ := hs g
  exact LinearMap.range_comp_le_range b.toLinearMap i

theorem lowest_surj (hv : V.IsHarishChandra)
    (h : ∀ Q : G.SimpleQuotient V, G.Occurs Q.Y μ)
    (hl : Module.finrank ℂ (G.hw V μ) = 1) (ho : G.Occurs V μ) (hx : G.Occurs X μ)
    {i : B.V →ₗ[ℂ] V.V} {f : B.V →ₗ[ℂ] X.V}
    (hi : B.Intertwines V i) (hf : B.Intertwines X f)
    (ha : Function.Injective i) (hb : Function.Surjective f) :
    Function.Surjective i := by
  obtain ⟨v,hv',hn⟩ := (G.occurs_iff_highest V hv μ).mp ho
  have ht := lowest_range hx ((G.mult_eq V hv μ).trans hl) hi hf ha hb
  rw [G.space_eq V hv] at ht
  apply LinearMap.range_eq_top.mp
  apply UnitaryPair.generated_by_line hv h hl hv' hn _ (ht (Compact.highest_le _ _ hv'))
  rintro z _ ⟨x,rfl⟩
  exact ⟨_,hi.1 z x⟩
end

section
/-! ## A subquotient containing the generating type is a quotient -/

open Representations RationalComodule
variable {μ : Dominant p q}

theorem quotient_of_generating_type (hx : X.IsSubquotient V) (hc : X.IsHarishChandra)
    (hi : X.IsIrreducible) (hv : V.IsHarishChandra)
    (h : ∀ Q : G.SimpleQuotient V, G.Occurs Q.Y μ)
    (hl : Module.finrank ℂ (G.hw V μ) = 1) (ho : G.Occurs V μ) (hxμ : G.Occurs X μ) :
    ∃ Q : G.SimpleQuotient V, Q.Y = X := by
  obtain ⟨B, i, f, ha, hb⟩ := hx
  have hs := lowest_surj hv h hl ho hxμ (morphism_intertwines i) (morphism_intertwines f) ha hb
  let e := isoOfBijective i ⟨ha, hs⟩
  exact ⟨⟨X, hc, hi, e.inv ≫ f, hb.comp (surjective_of_epi e.inv)⟩, rfl⟩

open Angular
variable {h : ℕ} {γ : Weight q} {ν : Fin q → ℝ}

theorem Blocks.Labels.prescribed_type (hd : D.Labels G X) (hs : D.Saturated h)
    (ha : Antitone γ) (he : characters γ ν = D.paired) :
    G.Lowest X (dominantLower p ha) := by
  obtain ⟨_,d,hv,rfl,⟨μ,hμ,ho⟩,_⟩ := hd
  have he' : μ = dominantLower p ha :=
    Subtype.ext (hμ.trans (prescribed hv hs ha he))
  rwa [← he']
end

end Upq.Aq

end
