import Upq.SinglePieri
import Upq.Determinant

/-! # Realization of dominant integral weights by simple compact types

After a determinant twist the weight is a partition. Removing the last
positive box reduces the degree, and the defining Pieri rule restores it.
-/

noncomputable section
namespace Upq.Angular.Space
open Finset
variable {n : ℕ}

abbrev unitType (n : ℕ) : Space n where
  V := ℂ
  E _ _ := 0

theorem unit_simple : (unitType n).Simple 0 := by
  have hw (x : ℂ) : x ∈ (unitType n).weight 0 := by intro i; simp [unitType]
  refine ⟨⟨?_,?_,fun x ↦ Submodule.subset_span ⟨0,hw x⟩⟩,
    fun _ _ _ ↦ le_rfl,?_,1,hw 1,one_ne_zero,fun _ _ _ ↦ rfl⟩
  · intros; simp [unitType]
  · intros; simp [unitType]
  · intro S _ hn
    obtain ⟨x,hx,hx₀⟩ := (Submodule.ne_bot_iff _).mp hn
    refine top_unique fun y _ ↦ ?_
    have he : (y / x : ℂ) • x = y := div_mul_cancel₀ _ hx₀
    exact he ▸ S.smul_mem (y / x : ℂ) hx

variable (H : Space n → Prop)
  (unit : H (unitType n))
  (step : ∀ {L N : Space n}, H L → Embedding N L.defining → H N)
  (det : ∀ {L : Space n} (r : ℤ), H L → H (L.twist r))

include unit step in
private theorem polynomial_with (δ : Weight n) (hd : Antitone δ) (hp : ∀ i, 0 ≤ δ i) :
    ∃ L : Space n, L.Simple δ ∧ H L := by
  classical
  by_cases ht : ∃ i, 0 < δ i
  · let A := univ.filter fun i ↦ 0 < δ i
    have ha : A.Nonempty := by simpa [A,Finset.Nonempty] using ht
    let k := A.max' ha
    have hk : 0 < δ k := (mem_filter.mp (A.max'_mem ha)).2
    have h₁ : Antitone (δ - box k) := by
      intro i j hij
      rcases hij.eq_or_lt with rfl|hij
      · exact le_rfl
      have hij' := hd hij.le
      simp only [Pi.sub_apply,box]
      split_ifs with h h' <;> subst_vars
      all_goals try omega
      have h₀ : ¬ 0 < δ j := fun e ↦
        hij.not_ge (A.le_max' j (mem_filter.mpr ⟨mem_univ _,e⟩))
      omega
    have h₂ (i) : 0 ≤ (δ - box k) i := by
      simp only [Pi.sub_apply,box]; have := hp i; split <;> subst_vars <;> omega
    have lt : ∑ i, ((δ - box k) i).toNat < ∑ i, (δ i).toNat := by
      refine sum_lt_sum (fun i _ ↦ ?_) ⟨k,mem_univ _,?_⟩ <;>
        simp only [Pi.sub_apply,box] <;> split_ifs <;> omega
    obtain ⟨M,hm,hu⟩ := polynomial_with _ h₁ h₂
    obtain ⟨D,hD⟩ := (External.pieri hm).1
    obtain ⟨i,hi⟩ := hD.2 δ ⟨hd,k,(sub_add_cancel _ _).symm⟩
    exact ⟨D.L i,hi ▸ D.simple i,step hu (D.emb i)⟩
  · have he : δ = 0 := funext fun i ↦ le_antisymm
      (le_of_not_gt (fun e ↦ ht ⟨i,e⟩)) (hp i)
    subst δ
    exact ⟨_,unit_simple,unit⟩
termination_by ∑ i, (δ i).toNat

include unit step det in
/-- A simple module of the prescribed highest weight can be chosen in
any class closed under defining Pieri summands and determinant twists. -/
theorem simple_with {δ : Weight n} (hd : Antitone δ) : ∃ L : Space n, L.Simple δ ∧ H L := by
  let r : ℤ := ∑ i, |δ i|
  have hp (i) : 0 ≤ translate δ r i := by
    have ht : |δ i| ≤ r := single_le_sum (f := fun j ↦ |δ j|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)
    unfold translate
    have := (neg_le_abs (δ i)).trans ht
    omega
  obtain ⟨L,hL,h⟩ := polynomial_with H unit step _ (translate_antitone hd r) hp
  exact ⟨L.twist (-r),by simpa only [translate_neg] using hL.twist (-r),det (-r) h⟩

theorem External.simple {δ : Weight n} (hd : Antitone δ) : ∃ L : Space n, L.Simple δ := by
  obtain ⟨L,hL,_⟩ := simple_with (fun _ ↦ True) trivial (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) hd
  exact ⟨L,hL⟩

end Upq.Angular.Space
