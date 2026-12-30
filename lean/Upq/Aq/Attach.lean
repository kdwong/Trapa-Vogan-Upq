import Upq.Aq.DualPolynomial

/-! # Permutations fixing a complement and sums over these permutations -/

noncomputable section
open Finset Equiv
namespace Upq.Aq.Pf
open Angular
variable {q n : ℕ} {I J U V : Columns} {c d : Column}
  {D S T : Rows} {t a b : ℤ} {α β γ : Type}
open scoped Classical
variable {s v : Table q} {m : Multiset ℤ}

section
variable (e : α ↪ β)

def expand (σ : Perm α) : Perm β := σ.extendDomain (Equiv.ofInjective e e.injective)

theorem expand_eq (σ : Perm α) (x : α) : expand e σ (e x) = e (σ x) :=
  Perm.extendDomain_apply_image σ (Equiv.ofInjective e e.injective) x

theorem expand_fix (σ : Perm α) {x : β} (hx : x ∉ Set.range e) : expand e σ x = x :=
  Perm.extendDomain_apply_not_subtype _ _ hx

theorem expand_inj : Function.Injective (expand e) := by
  intro σ τ h
  ext i
  apply e.injective
  rw [← expand_eq,← expand_eq,h]

def Confined (e : α ↪ β) (τ : Perm β) : Prop := ∀ x, x ∉ Set.range e → τ x = x

theorem confined (σ : Perm α) : Confined e (expand e σ) := fun _ ↦ expand_fix e σ

theorem confined_iff {τ : Perm β} : Confined e τ ↔ ∃ σ : Perm α, expand e σ = τ := by
  refine ⟨?_,?_⟩
  · intro h
    have he (x) : τ x ∈ Set.range e ↔ x ∈ Set.range e := by
      by_cases hx : x ∈ Set.range e
      · refine ⟨fun _ ↦ hx,fun _ ↦ by_contra fun hn ↦ hn ?_⟩
        have hh := τ.injective (h (τ x) hn)
        rwa [hh]
      rw [h _ hx]
    let σ := τ.subtypePerm (p := Set.range e) he
    let f := (Equiv.ofInjective e e.injective)
    refine ⟨(f.trans σ).trans f.symm,?_⟩
    ext x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hx
      rw [expand_eq]
      exact congrArg Subtype.val (f.apply_symm_apply (σ (f i)))
    rw [expand_fix _ _ hx,h _ hx]
  rintro ⟨_,rfl⟩
  exact confined _ _

theorem ε_expand [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (σ : Perm α) :
    ε (expand e σ) = ε σ := by
  simp [ε,expand,Perm.sign_extendDomain]

theorem sum_confined [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (F : Perm β → ℂ) :
    ∑ τ, (if Confined e τ then F τ else 0) = ∑ σ, F (expand e σ) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun σ _ ↦ expand e σ)
  · exact fun _ _ ↦ mem_filter.mpr ⟨mem_univ _,confined _ _⟩
  · exact fun _ _ _ _ h ↦ expand_inj _ h
  · intro τ h
    obtain ⟨σ,rfl⟩ := (confined_iff _).mp (mem_filter.mp h).2
    exact ⟨σ,mem_univ _,rfl⟩
  exact fun _ _ ↦ rfl

end

theorem enum_succ (f : Fin (q+1) → α) :
    enum f = f 0 ::ₘ enum (fun i : Fin q ↦ f i.succ) := by
  rw [enum_ofFn,List.ofFn_succ,enum_ofFn]
  rfl

def tailPos (q : ℕ) : Pos q ↪ Pos (q+1) where
  toFun := Sum.map Fin.succ Fin.succ
  inj' := by rintro (i|i) (j|j) h <;> simp_all

theorem tail_range (x : Pos (q+1)) :
    x ∈ Set.range (tailPos q) ↔ x ≠ .inl 0 ∧ x ≠ .inr 0 := by
  constructor
  · rintro ⟨i,rfl⟩; cases i
    · change Sum.inl (Fin.succ _) ≠ _ ∧ Sum.inl (Fin.succ _) ≠ _; simp
    change Sum.inr (Fin.succ _) ≠ _ ∧ Sum.inr (Fin.succ _) ≠ _; simp
  intro h
  rcases x with i|i <;> cases i using Fin.cases
  · simp at h
  · exact ⟨.inl _,rfl⟩
  · simp at h
  · exact ⟨.inr _,rfl⟩

theorem confined_tail (τ : Perm (Pos (q+1))) :
    Confined (tailPos q) τ ↔ τ (.inl 0) = .inl 0 ∧ τ (.inr 0) = .inr 0 := by
  simp only [Confined,tail_range,not_and_or,not_not]
  exact ⟨fun h ↦ ⟨h _ (Or.inl rfl),h _ (Or.inr rfl)⟩,
    by rintro ⟨h,g⟩ x (rfl|rfl) <;> assumption⟩

/-! ## Marking an edge whose two occurrences are prescribed -/

def simultaneously (π : Perm (Fin q)) : Perm (Pos q) := π.sumCongr π

theorem simultaneously_ε (π : Perm (Fin q)) : ε (simultaneously π) = 1 := by
  simp [simultaneously]

theorem simultaneously_labels (π : Perm (Fin q)) (s : Table q) :
    labels (s ∘ simultaneously π) = labels s := enum_comp π (edge s)

theorem simultaneously_fits (π : Perm (Fin q)) (m : Multiset ℤ) (s : Table q) :
    Fits m (s ∘ simultaneously π) ↔ Fits m s := by
  have he : left (s ∘ simultaneously π) = left s := enum_comp π (fun i ↦ (upperAt s i).1)
  rw [Fits,Fits,he]
  apply and_congr_right
  intro _
  exact ⟨fun h j ↦ by obtain ⟨i,rfl⟩ := π.surjective j; exact h i,fun h i ↦ h (π i)⟩

theorem summand_renumber (m : Multiset ℤ) (s : Table q) (F : Rows → ℂ)
    (π : Perm (Fin q)) (σ : Perm (Pos q)) :
    summand m s F (σ * simultaneously π) = summand m s F σ := by
  unfold summand
  rw [ε_mul,simultaneously_ε,mul_one,show s ∘ (σ * simultaneously π) =
    (s ∘ σ) ∘ simultaneously π from rfl,simultaneously_fits,simultaneously_labels]

def Marks (σ : Perm (Pos (q+1))) (i : Fin (q+1)) : Prop :=
  σ (.inl i) = .inl 0 ∧ σ (.inr i) = .inr 0

theorem marked_moment (s : Table (q+1)) (m : Multiset ℤ) (D : Rows)
    (hh : ∀ σ : Perm (Pos (q+1)), Fits m (s ∘ σ) → labels (s ∘ σ) = D → ∃ i, Marks σ i) :
    coeff m s D = ((q:ℂ)+1) * ∑ σ : Perm (Pos q), summand m s (delta D) (expand (tailPos q) σ) := by
  let F := summand m s (delta D)
  have hone (σ : Perm (Pos (q+1))) : F σ = ∑ i, if Marks σ i then F σ else 0 := by
    by_cases hz : F σ = 0
    · simp [hz]
    obtain ⟨hf,hl⟩ : Fits m (s ∘ σ) ∧ labels (s ∘ σ) = D := by
      simpa [F,summand,delta] using hz
    obtain ⟨i,hi⟩ := hh σ hf hl
    rw [sum_eq_single_of_mem i (mem_univ _),if_pos hi]
    exact fun j _ hj ↦ if_neg fun he ↦ hj (Sum.inl.inj (σ.injective (he.1.trans hi.1.symm)))
  have he (i : Fin (q+1)) : (∑ σ, if Marks σ i then F σ else 0) =
      ∑ σ : Perm (Pos q), F (expand (tailPos q) σ) := by
    rw [← sum_confined,← Equiv.sum_comp (Equiv.mulRight (simultaneously (swap 0 i)))]
    apply sum_congr rfl
    intro σ _
    let π : Perm (Fin (q+1)) := swap 0 i
    change (if Marks (σ * simultaneously π) i then F (σ * simultaneously π) else 0) = _
    have he : Marks (σ * simultaneously π) i ↔ Confined (tailPos q) σ := by
      rw [confined_tail]
      change σ (.inl (π i)) = _ ∧ σ (.inr (π i)) = _ ↔ _
      rw [show π i = 0 from swap_apply_right _ _]
    rw [he,show F (σ * simultaneously π) = F σ from summand_renumber _ _ _ _ _]
  change (∑ σ, F σ) = _
  conv_lhs => arg 2; ext σ; rw [hone]
  rw [sum_comm]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,F]

section
/-! ## Attaching one pair with two new occurrences -/

variable {u : Angular.Row} {ρ : ℤ → ℤ}

def retag (ρ : ℤ → ℤ) (z : Cell) : Cell := (ρ z.1,z.2)

def attach (u : Angular.Row) (a : ℤ) (ρ : ℤ → ℤ) (s : Table q) : Table (q+1)
  | .inl i => Fin.cases (0,u.u) (fun j ↦ retag ρ (upperAt s j)) i
  | .inr i => Fin.cases (a,u.v) (fun j ↦ retag ρ (lowerAt s j)) i

theorem attach_tail (s : Table q) (i : Pos q) :
    attach u a ρ s (tailPos q i) = retag ρ (s i) := by cases i <;> rfl

theorem attach_enum (u : Angular.Row) (a : ℤ) (ρ : ℤ → ℤ) (s : Table q) :
    enum (attach u a ρ s) = (0,u.u) ::ₘ (a,u.v) ::ₘ (enum s).map (retag ρ) := by
  rw [enum_sum,enum_succ,enum_succ (attach u a ρ s ∘ Sum.inr),Multiset.cons_add,
    Multiset.add_cons,enum_sum s,Multiset.map_add,enum_map,enum_map]
  rfl

theorem attach_expand (σ : Perm (Pos q)) :
    attach u a ρ s ∘ expand (tailPos q) σ = attach u a ρ (s ∘ σ) := by
  funext x
  rw [Function.comp_apply]
  by_cases h : x ∈ Set.range (tailPos q)
  · obtain ⟨i,rfl⟩ := h
    rw [expand_eq,attach_tail,attach_tail]
    rfl
  rw [expand_fix _ _ h]
  simp only [tail_range,not_and_or,not_not] at h
  rcases h with rfl|rfl <;> rfl

theorem attach_labels (u : Angular.Row) (a : ℤ) (ρ : ℤ → ℤ) (s : Table q) :
    labels (attach u a ρ s) = u ::ₘ labels s := by
  rw [labels,enum_succ]
  have he : edge (attach u a ρ s) 0 = u := pair_eq.mpr (.inl ⟨rfl,rfl⟩)
  rw [he]
  rfl

theorem attach_fits (hρ : StrictMono ρ) (ha : 0 < a) :
    Fits (0 ::ₘ m.map ρ) (attach u a ρ s) ↔ Fits m s := by
  have he : left (attach u a ρ s) = 0 ::ₘ (left s).map ρ := by
    rw [left,enum_succ,left,enum_map]
    rfl
  rw [Fits,Fits,he,Multiset.cons_inj_right,(Multiset.map_injective hρ.injective).eq_iff]
  apply and_congr_right
  intro _
  refine ⟨fun h i ↦ hρ.lt_iff_lt.mp (h i.succ),?_⟩
  intro h i
  cases i using Fin.cases
  · exact ha
  exact hρ (h _)

theorem marked_coeff (s : Table q) (m : Multiset ℤ) (D : Rows)
    (hρ : StrictMono ρ) (ha : 0 < a)
    (hh : ∀ σ : Perm (Pos (q+1)), Fits (0 ::ₘ m.map ρ) (attach u a ρ s ∘ σ) →
      labels (attach u a ρ s ∘ σ) = u ::ₘ D → ∃ i, Marks σ i) :
    coeff (0 ::ₘ m.map ρ) (attach u a ρ s) (u ::ₘ D) = ((q:ℂ)+1) * coeff m s D := by
  rw [marked_moment _ _ _ hh,coeff,moment]
  congr 1
  apply sum_congr rfl
  intro σ _
  rw [summand,summand,attach_expand,attach_labels,attach_fits hρ ha,ε_expand]
  simp only [delta,Multiset.cons_inj_right]
end

end Upq.Aq.Pf

end
