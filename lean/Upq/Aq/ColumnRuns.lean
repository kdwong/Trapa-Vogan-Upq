import Upq.Aq.Functional

/-! # From an antidiagonal divisor to a run in distinct occurrences -/

noncomputable section
open Finset Equiv
namespace Upq.Aq.Pf
open Angular
variable {q n : ℕ} {I J U V : Columns} {c d : Column}
  {D S T : Rows} {t a b : ℤ} {α β γ : Type}
open scoped Classical
variable {s v : Table q} {m : Multiset ℤ}
variable {x y : Fin n → ℤ} {i j k : Fin n} {z w : ℤ} {M N : Rows} {F : Rows → ℂ}
open Function

theorem run_diagonal (hx : StrictMono x) (z : ℤ) :
    Run (diagonalRows z x) (z-n+1) z := by
  induction n generalizing z with
  | zero =>
    have he : diagonalRows z x = 0 := Multiset.card_eq_zero.mp (by simp [diagonalRows])
    rw [he]
    simpa using Run.nil (z+1)
  | succ n ih =>
    let y : Fin n → ℤ := x ∘ Fin.succ
    have hy : StrictMono y := fun _ _ h ↦ hx (Fin.succ_lt_succ_iff.mpr h)
    have hr := ih hy (z-1)
    have hl : AtLeast (z + x 0) (diagonalRows (z-1) y) := by
      intro v hv
      obtain ⟨i,rfl⟩ := mem_enum.mp hv
      rw [pair_γ]
      have hh := mono_span hx (Fin.zero_le i.succ)
      simp only [y,Function.comp_apply,Fin.val_zero,Fin.val_succ,line] at hh ⊢
      omega
    have he : diagonalRows z x = slot (z + x 0) z ::ₘ diagonalRows (z-1) y := by
      rw [diagonalRows,enum_succ,diagonalRows]
      simp only [slot,line,Fin.val_zero,Fin.val_succ,Nat.cast_add,Nat.cast_one,Nat.cast_zero,
        sub_zero,add_sub_cancel_left,y,Function.comp_apply]
      congr 2
      funext i
      rw [show z - ((i.val:ℤ)+1) = z-1-i.val by omega]
    rw [he,show z - ↑(n+1:ℕ) + 1 = z-1-n+1 by omega]
    simpa only [sub_add_cancel] using hr.append hl

theorem Divisible.run (h : Divisible c.high c.size D) : Reach D c.low c.high := by
  obtain ⟨x,M,hx,rfl⟩ := h
  have he : c.high - c.size + 1 = c.low := by unfold Column.high; omega
  exact ⟨_,le_add_self,by simpa only [he] using run_diagonal hx c.high⟩

theorem off_enum [Fintype α] [Fintype β] (r : α ↪ β) :
    ∃ N : Multiset β, univ.val = N + enum r ∧ ∀ i ∈ N, i ∉ Set.range r := by
  let L := univ.map r
  have he : enum r = L.val := (map_val _ _).symm
  have hle : L.val ≤ univ.val := by
    apply Multiset.le_iff_subset L.nodup |>.mpr
    intro b _
    simp
  rw [he]
  refine ⟨univ.val - L.val,(Multiset.sub_add_cancel hle).symm,?_⟩
  intro b hb hh
  have hn : (univ.val - L.val + L.val).Nodup := by rw [Multiset.sub_add_cancel hle]; exact univ.nodup
  have hl : b ∈ L := by obtain ⟨i,rfl⟩ := hh; exact mem_map.mpr ⟨_,mem_univ _,rfl⟩
  exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp hn).2.2 hb hl

section
variable {e : Fin n ↪ Pos q}

/-! ## The slots occupied by a single column -/

def number : Pos q → Fin q := Sum.elim id id

def other (x : Pos q) : Pos q := swapSides q x

theorem num_other (x : Pos q) : number (other x) = number x := by cases x <;> rfl
theorem num_eq {x y : Pos q} (h : number x = number y) : x = y ∨ x = other y := by
  rcases x with i|i <;> rcases y with j|j <;> change i = j at h <;> subst j <;>
    first | exact .inl rfl | exact .inr rfl

theorem edge_number (s : Table q) (r : Pos q) : edge s (number r) = pair (s r).2 (s (other r)).2 := by
  cases r
  · rfl
  exact pair_symm _ _

structure Indexes (s : Table q) (a z : ℤ) (e : Fin n ↪ Pos q) : Prop where
  tag : ∀ i, (s (e i)).1 = a
  value : ∀ i, (s (e i)).2 = line z i

theorem Layout.position (h : Layout (U ++ c :: V) s) :
    ∃ e : Fin c.size ↪ Pos q, Indexes s U.length c.high e := by
  have hh (i : Fin c.size) : ((U.length:ℤ),line c.high i) ∈ enum s := by
    have hx : line c.high i ∈ c.entries := by
      rw [Column.mem_entries]; unfold line Column.high; omega
    rw [h,cells_append,zero_add,cells_cons]
    exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl
      (Multiset.mem_map.mpr ⟨_,hx,rfl⟩))))
  choose e he using (fun i ↦ mem_enum.mp (hh i))
  have hi : Injective e := by
    intro i j hij
    have hh := (he i).symm.trans ((congrArg s hij).trans (he j))
    exact (line_anti c.high).injective (congrArg Prod.snd hh)
  exact ⟨⟨e,hi⟩,fun i ↦ congrArg Prod.fst (he i),fun i ↦ congrArg Prod.snd (he i)⟩

theorem Indexes.same_tag (h : Indexes s a z e) (τ : Perm (Fin n)) (r : Pos q) :
    (s (expand e τ r)).1 = (s r).1 := by
  by_cases hr : r ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hr
    rw [expand_eq,h.tag,h.tag]
  rw [expand_fix _ _ hr]

theorem Indexes.fits (h : Indexes s a z e) (τ : Perm (Fin n)) (σ : Perm (Pos q)) :
    Fits m (s ∘ (expand e τ * σ)) ↔ Fits m (s ∘ σ) := by
  simp only [Fits,left,Rising,upperAt,lowerAt,comp_apply,Perm.mul_apply,h.same_tag]

def transported (e : Fin n ↪ Pos q) (σ : Perm (Pos q)) :=
  e.trans σ.symm.toEmbedding

theorem Indexes.transport (h : Indexes s a z e) (σ : Perm (Pos q)) :
    Indexes (s ∘ σ) a z (transported e σ) := by
  constructor
  · intro i; change (s (σ (σ.symm (e i)))).1 = _; rw [apply_symm_apply,h.tag]
  intro i; change (s (σ (σ.symm (e i)))).2 = _; rw [apply_symm_apply,h.value]

theorem Indexes.permute (_h : Indexes s a z e) (σ : Perm (Pos q)) (τ : Perm (Fin n)) :
    s ∘ (expand e τ * σ) = (s ∘ σ) ∘ expand (transported e σ) τ := by
  funext r
  simp only [comp_apply,Perm.mul_apply]
  by_cases he : σ r ∈ Set.range e
  · obtain ⟨i,hi⟩ := he
    have hr : transported e σ i = r := by
      change σ.symm (e i) = r
      rw [hi,symm_apply_apply]
    rw [← hi,expand_eq,← hr,expand_eq]
    exact congrArg s (σ.apply_symm_apply _).symm
  have he' : r ∉ Set.range (transported e σ) := by
    rintro ⟨i,rfl⟩
    exact he ⟨i,(σ.apply_symm_apply _).symm⟩
  rw [expand_fix _ _ he,expand_fix _ _ he']

theorem Indexes.outside (h : Indexes s a z e) (hr : Rising s) (i : Fin n) :
    other (e i) ∉ Set.range e := by
  rintro ⟨j,hj⟩
  have he : (s (other (e i))).1 = (s (e i)).1 := by rw [← hj,h.tag,h.tag]
  generalize e i = p at he
  cases p with
  | inl r => exact (hr r).ne he.symm
  | inr r => exact (hr r).ne he

theorem Indexes.distinct (h : Indexes s a z e) (hr : Rising s) : Injective (number ∘ e) := by
  intro i j he
  rcases num_eq he with h'|h'
  · exact e.injective h'
  exact (h.outside hr j ⟨i,h'⟩).elim

/-! ## Expanding the signed sum along a column -/

theorem Indexes.unused (_h : Indexes s a z e) (r : Fin q)
    (hr : r ∉ Set.range (number ∘ e)) (τ : Perm (Fin n)) :
    edge (s ∘ expand e τ) r = edge s r := by
  have hn (p : Pos q) (hp : number p = r) : p ∉ Set.range e := by
    rintro ⟨i,rfl⟩
    exact hr ⟨i,hp⟩
  rw [edge,edge,upperAt,upperAt,lowerAt,lowerAt,comp_apply,comp_apply,
    expand_fix _ _ (hn (.inl r) rfl),expand_fix _ _ (hn (.inr r) rfl)]

theorem Indexes.terms (h : Indexes s a z e) (hr : Rising s) :
    ∃ (x : Fin n → ℤ) (M : Rows), ∀ τ : Perm (Fin n),
      labels (s ∘ expand e τ) = top z (x ∘ (τ⁻¹ : Perm (Fin n))) M := by
  let r : Fin n ↪ Fin q := ⟨number ∘ e,h.distinct hr⟩
  let x := fun i ↦ (s (other (e i))).2
  obtain ⟨N,hN,hmem⟩ := off_enum r
  refine ⟨x,N.map (edge s),?_⟩
  intro τ
  have ht : N.map (edge (s ∘ expand e τ)) = N.map (edge s) :=
    Multiset.map_congr rfl (fun j hj ↦ h.unused j (hmem _ hj) _)
  rw [labels,enum,hN,Multiset.map_add,ht,top,enum_map,diagonalRows]
  apply congrArg
  rw [← enum_comp τ (fun i ↦ pair (line z i) ((x ∘ (τ⁻¹ : Perm (Fin n))) i))]
  apply congrArg enum
  funext i
  change edge (s ∘ expand e τ) (number (e i)) = pair (line z (τ i)) (x (τ.symm (τ i)))
  rw [edge_number,comp_apply,expand_eq,h.value,comp_apply,expand_fix _ _ (h.outside hr i),
    symm_apply_apply]

theorem Indexes.minor (h : Indexes s a z e) (hr : Rising s) (F : Rows → ℂ) :
    ∃ (x : Fin n → ℤ) (M : Rows),
      (∀ τ : Perm (Fin n), labels (s ∘ expand e τ) = top z (x ∘ (τ⁻¹ : Perm (Fin n))) M) ∧
      (∑ τ : Perm (Fin n), ε τ * F (labels (s ∘ expand e τ))) = Pf.minor z x M F := by
  obtain ⟨x,M,hx⟩ := h.terms hr
  refine ⟨x,M,hx,?_⟩
  apply Fintype.sum_equiv (Equiv.inv (Perm (Fin n)))
  intro τ
  change _ = ε τ⁻¹ * F (top z (x ∘ (τ⁻¹ : Perm (Fin n))) M)
  rw [hx,ε_inv]

theorem Indexes.vanish (h : Indexes s a z e) (hv : Vanish z n F t)
    (hc : ∀ D ∈ family s, t ≤ cost D) (σ : Perm (Pos q)) :
    ∑ τ : Perm (Fin n), summand m s F (expand e τ * σ) = 0 := by
  simp only [summand,h.fits]
  by_cases hf : Fits m (s ∘ σ)
  · obtain ⟨x,M,hx,he⟩ := (h.transport σ).minor hf.2 F
    have hh (τ : Perm (Fin n)) : t ≤ cost (top z (x ∘ τ) M) := by
      have ht := hc _ (mem_family s (expand e τ⁻¹ * σ))
      rwa [h.permute,hx,inv_inv] at ht
    rw [hv.all x M hh] at he
    simp only [if_pos hf,h.permute,ε_mul,ε_expand,mul_comm _ (ε σ),mul_assoc,
      ← mul_sum,he,mul_zero]
  simp only [if_neg hf,sum_const_zero]

theorem Indexes.zero (h : Indexes s a z e) (hv : Vanish z n F t)
    (hc : ∀ D ∈ family s, t ≤ cost D) : moment m s F = 0 := by
  have he (τ : Perm (Fin n)) : (∑ σ, summand m s F (expand e τ * σ)) = moment m s F :=
    Equiv.sum_comp (Equiv.mulLeft (expand e τ)) _
  have hh : (∑ τ : Perm (Fin n), ∑ σ, summand m s F (expand e τ * σ)) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero (fun σ _ ↦ h.vanish hv hc σ)
  simp only [he,sum_const,card_univ,nsmul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

/-! ## The column restriction and the reduction to Section 23 -/

theorem Least.divisible (h : Least I D) (hs : Layout I s) (he : Indexes s a z e) :
    Divisible z n D := by
  by_contra hn
  obtain ⟨A,hA,hmin⟩ := (family s).exists_min_image cost ⟨D,h.supp.mem hs⟩
  obtain ⟨F,hF,hne⟩ := h.separate hs hn (cost D - cost A).toNat
  exact hne (he.zero hF (fun E hE ↦ by have := hmin E hE; omega))

theorem Least.run (h : Least I D) (hc : c ∈ I) : Reach D c.low c.high := by
  obtain ⟨U,V,rfl⟩ := List.append_of_mem hc
  obtain ⟨s,hs⟩ := layout h.supp.sig
  obtain ⟨e,he⟩ := hs.position
  exact (h.divisible hs he).run

theorem Criterion.runs (A : Criterion) : ColumnRuns :=
  fun hg _ hc ↦ (A.least hg).run hc

theorem Criterion.results (A : Criterion) : PolynomialResults := A.by_runs A.runs

theorem Criterion.theorem13 (A : Criterion) {p q : ℕ} (G : UnitaryPair p q) :
    G.Theorem13 := by_polynomials A.results G
end

end Upq.Aq.Pf

end
