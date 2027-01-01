import Upq.Aq.OuterCharacter

/-! # The compact degree for nested parabolics -/

noncomputable section
open ClassicalFPP Finset
open scoped Classical
namespace Upq.Aq
open Blocks
variable {p q m n : ℕ} {I : Columns} {G : UnitaryPair p q} {P : Parabolic G I}

namespace Vogan.Data

private def cross (r : Fin m → ℕ) : ℕ :=
  ∑ k, ∑ l, if l < k then r k * r l else 0

private theorem count (v : Fin n → Fin m) (r : Fin m → ℕ)
    (hv : ∀ k, (univ.filter fun i ↦ v i = k).card = r k) :
    (univ.filter fun ij : Fin n × Fin n ↦ v ij.2 < v ij.1).card = cross r := by
  rw [card_filter,Fintype.sum_prod_type,← sum_fiberwise' univ v
    (fun k ↦ ∑ j, if v j < k then (1 : ℕ) else 0)]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_const,smul_eq_mul,hv,sum_boole,Nat.cast_id,Layout.fiber_card v (fun l ↦ l < k),mul_sum]
  simp only [hv,mul_ite,mul_zero]

private theorem degree_count {D : Vogan.Data p q} (h : D.Standard) :
    D.degree = cross D.r + cross D.s := by
  exact congrArg₂ (· + ·) (count D.top D.r h.rows) (count D.bottom D.s h.columns)

private theorem split {t : Fin m → Fin I.length} (ho : Antitone t)
    {n : Fin I.length → ℕ} (r : Fin m → ℕ) (s : ∀ i, Fin (n i) → ℕ)
    (f : Column → ℕ) (hs : ∀ i, ∑ k, s i k = f I[i])
    (hr : ∀ i, ∃ g : Fin (n i) → Fin m, StrictMono g ∧
      (∀ k, (∃ j, g j = k) ↔ t k = i) ∧ ∀ k, r (g k) = s i k) :
    cross r = Layout.products I f + ∑ i, cross (s i) := by
  have size (i) : ∑ k ∈ univ with t k = i, r k = f I[i] := by
    obtain ⟨g,hg,hi,he⟩ := hr i
    rw [Refinement.fibre hg hi]
    simp only [he,hs]
  unfold cross Layout.products
  rw [← sum_fiberwise univ t,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm,← sum_fiberwise univ t]
  conv_rhs => rhs; rw [← Fintype.sum_ite_eq i
    (fun _ ↦ ∑ k, ∑ l, if l < k then s i k * s i l else 0)]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst j
    obtain ⟨g,hg,hi,he⟩ := hr i
    rw [Refinement.fibre hg hi]
    simp only [lt_self_iff_false,if_false,ite_true,zero_add]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [Refinement.fibre hg hi]
    simp only [hg.lt_iff_lt,he]
  rw [if_neg hij,add_zero,← size i,← size j]
  trans ∑ l ∈ univ with t l = j, ∑ k ∈ univ with t k = i, if i < j then r k * r l else 0
  swap
  · by_cases h : i < j <;> simp [h,mul_sum,sum_mul]
  refine sum_congr rfl fun l hl ↦ sum_congr rfl fun k hk ↦ ?_
  have ht : l < k ↔ i < j := by
    have a := (mem_filter.mp hk).2
    have b := (mem_filter.mp hl).2
    rw [← a,← b] at hij ⊢
    exact ⟨fun h ↦ (ho h.le).lt_of_ne hij,fun h ↦ lt_of_not_ge fun e ↦ h.not_ge (ho e)⟩
  simp only [ht]

/-- The compact roots split into the outer compact roots and
the disjoint union of the compact roots in each inner nilradical. -/
theorem degree_add {F : Factors P} {D : Vogan.Data p q} {E : F.Parameters}
    {t : Fin D.length → Fin I.length} (h : D.Standard) (ho : Antitone t)
    (h' : ∀ i, (E i).Standard) (hr : ∀ i, D.Restriction t i (E i)) :
    D.degree = P.N.degree + ∑ i, (E i).degree := by
  simp only [P.degree_eq,← Layout.products_degree,degree_count h,degree_count (h' _),sum_add_distrib]
  rw [split ho D.r (fun i ↦ (E i).r) Column.r (fun i ↦
      (Blocks.size_sum _ _ (h' i).rows).trans (F.upper i).symm) (by
        intro i
        obtain ⟨g,hg,hi,hf⟩ := hr i
        exact ⟨g,hg,hi,fun k ↦ congrArg Prod.fst (hf k)⟩),
    split ho D.s (fun i ↦ (E i).s) Column.s (fun i ↦
      (Blocks.size_sum _ _ (h' i).columns).trans (F.lower i).symm) (by
        intro i
        obtain ⟨g,hg,hi,hf⟩ := hr i
        exact ⟨g,hg,hi,fun k ↦ congrArg (fun u ↦ u.2.1) (hf k)⟩)]
  ac_rfl

end Vogan.Data
end Upq.Aq
end
