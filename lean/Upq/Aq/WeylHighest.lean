import Upq.Aq.WeylSeries
import Upq.Aq.CompactDominance

/-! # The highest weight is the only weight with the extremal shifted norm -/

noncomputable section
open Upq.Angular Finset Equiv
open scoped Classical
namespace Upq.CompactCharacter
variable {n : ℕ}

open Upq.Aq.Pf Upq.Aq.Pf.CompactWeights
variable {V : Space n} {μ a : Angular.Weight n}

theorem dominated (hs : V.Simple μ) (ha : degree V a ≠ 0) :
    Dominated a μ ∧ ∑ i, a i = ∑ i, μ i := by
  have hp : 0 < Module.finrank ℂ (V.weight a) :=
    Nat.pos_of_ne_zero fun h ↦ ha (by rw [degree,h,Nat.cast_zero])
  have := Module.finrank_pos_iff.mp hp
  obtain ⟨v,hv⟩ := exists_ne (0 : V.weight a)
  have hn : v.val ≠ 0 := fun h ↦ hv (Subtype.ext h)
  exact ⟨Space.External.dominance hs v.property hn,CompactWeights.total hs v.property hn⟩

theorem rearrange (hv : V.Rational) {a b : Angular.Weight n} (h : enum a = enum b) :
    degree V a = degree V b :=
  congrArg Nat.cast (le_antisymm (rearrange_le hv h) (rearrange_le hv h.symm))

theorem square_sum (hs : V.Simple μ) (ha : degree V a ≠ 0) :
    ∑ i, a i ^ 2 ≤ ∑ i, μ i ^ 2 := by
  let σ := Tuple.sort (fun i ↦ -a i)
  let b := a ∘ σ
  have ha' : Antitone b := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i ↦ -a i) hij)
  have hb : degree V b ≠ 0 := (rearrange hs.rational (enum_comp σ a)).trans_ne ha
  have hu : ∑ i, b i ^ 2 = ∑ i, a i ^ 2 := Equiv.sum_comp σ (fun i ↦ a i ^ 2)
  rw [← hu]
  by_cases h : b = μ
  · rw [h]
  obtain ⟨hd,ht⟩ := dominated hs hb
  exact (hd.strict ha' ht h).le

theorem extremal (hs : V.Simple μ) (ha : degree V a ≠ 0)
    (he : casimirValue a = casimirValue μ) : a = μ := by
  obtain ⟨hd,ht⟩ := dominated hs ha
  rw [casimir_eq,casimir_eq,Int.cast_inj,score,score,ht,add_left_inj] at he
  have h := square_sum hs ha
  have hl := hd.test ht (c := fun i ↦ -(i.val : ℤ)) (fun i j hij ↦ neg_le_neg (Int.ofNat_le.mpr hij))
  funext i
  have h₁ (r : ℤ) (hr : r = 1 ∨ r = -1) :=
    hd.test ht (c := fun j ↦ -(j.val : ℤ) + if j = i then r else 0) (by
      intro j k hjk
      dsimp
      split_ifs <;> omega)
  have h₂ := h₁ 1 (.inl rfl)
  have h₃ := h₁ (-1) (.inr rfl)
  simp only [add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,if_true,one_mul,
    neg_mul] at h₂ h₃
  simp only [neg_mul] at he hl
  omega

theorem permuted (hs : V.Simple μ) (σ : Perm (Fin n)) :
    degree V (μ ∘ σ) = 1 := by
  rw [rearrange hs.rational (enum_comp σ μ),degree,Space.External.highestLine hs,Nat.cast_one]

theorem extreme_shift (hs : V.Simple μ) (ha : degree V a ≠ 0) (σ : Perm (Fin n)) :
    casimirValue (a + shift σ) = casimirValue μ ↔ a = μ ∘ σ := by
  constructor
  · intro he
    have h : a ∘ σ.symm = μ := by
      refine extremal hs ((rearrange hs.rational (enum_comp σ.symm a)).trans_ne ha) ?_
      rw [← casimir_shift _ σ,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
      exact he
    rw [← h,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
  rintro rfl
  exact casimir_shift _ _

end Upq.CompactCharacter
