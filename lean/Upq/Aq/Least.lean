import Upq.Aq.Pairings

/-! # Coefficients of the alternating sum on labelled matchings

The choice of initial enumeration fixes the common sign. Numbering the
edges contributes a common factorial. Neither choice affects support. -/

noncomputable section
open Finset Equiv
namespace Upq.Aq.Pf
open Angular
variable {q n : ℕ} {I J U V : Columns} {c d : Column}
  {D S T : Rows} {t a b : ℤ} {α β γ : Type}
open scoped Classical
variable {s v : Table q} {m : Multiset ℤ}

def delta (D S : Rows) : ℂ := if S = D then 1 else 0

def summand (m : Multiset ℤ) (s : Table q) (F : Rows → ℂ) (σ : Perm (Pos q)) : ℂ :=
  if Fits m (s ∘ σ) then ε σ * F (labels (s ∘ σ)) else 0

def moment (m : Multiset ℤ) (s : Table q) (F : Rows → ℂ) : ℂ :=
  ∑ σ, summand m s F σ

def coeff (m : Multiset ℤ) (s : Table q) (D : Rows) : ℂ := moment m s (delta D)

def Support (I : Columns) (D : Rows) : Prop :=
  ∃ n, ∃ v : Table n, Layout I v ∧ coeff (opens 0 I) v D ≠ 0

theorem moment_comp (m : Multiset ℤ) (s : Table q) (F : Rows → ℂ) (τ : Perm (Pos q)) :
    moment m (s ∘ τ) F = ε τ * moment m s F := by
  unfold moment
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft τ),mul_sum]
  apply sum_congr rfl
  intro σ _
  change summand _ _ _ _ = _ * summand _ _ _ (τ * σ)
  rw [summand,summand,ε_mul,show s ∘ (τ*σ : Perm (Pos q)) = (s ∘ τ) ∘ σ from rfl]
  split <;> simp [← mul_assoc]

theorem moment_equivariant (h : enum s = enum v) (m : Multiset ℤ) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ F, moment m v F = z * moment m s F := by
  obtain ⟨τ,rfl⟩ := enum_equiv h
  exact ⟨ε τ,ε_ne _,fun F ↦ moment_comp _ _ _ _⟩

theorem Layout.support (h : Layout I s) :
    Support I D ↔ coeff (opens 0 I) s D ≠ 0 := by
  refine ⟨?_,fun hc ↦ ⟨_,s,h,hc⟩⟩
  rintro ⟨n,v,hv,hc⟩
  have he := congrArg Multiset.card (h.trans hv.symm)
  simp [Pos] at he
  obtain rfl : q = n := by omega
  obtain ⟨z,_,hz⟩ := moment_equivariant (h.trans hv.symm) (opens 0 I)
  intro hzero
  exact hc ((hz (delta D)).trans (by rw [show moment _ s (delta D) = 0 from hzero,mul_zero]))

theorem coeff_witness (h : coeff m s D ≠ 0) :
    ∃ σ : Perm (Pos q), Fits m (s ∘ σ) ∧ labels (s ∘ σ) = D := by
  obtain ⟨σ,_,hσ⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨σ,by simpa [summand,delta] using hσ⟩

@[simp] theorem labels_card (s : Table q) : (labels s).card = q := by simp [labels]

theorem Support.matches (h : Support I D) : ∃ v : Table D.card, Matches I v ∧ labels v = D := by
  obtain ⟨n,v,hv,hc⟩ := h
  obtain ⟨σ,hs,rfl⟩ := coeff_witness hc
  rw [labels_card]
  exact ⟨_,⟨hv.permute _,hs⟩,rfl⟩

theorem Support.sig (h : Support I D) : Signature I D.card D.card := by
  obtain ⟨_,hs,_⟩ := h.matches
  exact hs.sig

theorem Support.ends (h : Support I D) : entries I = endpoints D := by
  obtain ⟨s,hs,he⟩ := h.matches
  exact hs.1.endpoints.symm.trans (congrArg endpoints he)

theorem Support.card (h : Support I D) (hs : Signature I q q) : D.card = q :=
  h.sig.1.symm.trans hs.1

def family (s : Table q) : Finset Rows :=
  univ.image fun σ : Perm (Pos q) ↦ labels (s ∘ σ)

theorem mem_family (s : Table q) (σ : Perm (Pos q)) : labels (s ∘ σ) ∈ family s :=
  mem_image.mpr ⟨σ,mem_univ _,rfl⟩

theorem Support.mem (h : Support I D) (hs : Layout I s) : D ∈ family s := by
  obtain ⟨σ,_,rfl⟩ := coeff_witness (hs.support.mp h)
  exact mem_family _ _

theorem moment_sum (m : Multiset ℤ) (s : Table q) (F : Rows → ℂ) :
    moment m s F = ∑ D ∈ family s, coeff m s D * F D := by
  unfold coeff moment
  simp only [sum_mul]
  rw [sum_comm (s := family s)]
  apply sum_congr rfl
  intro σ _
  by_cases h : Fits m (s ∘ σ) <;> simp [summand,h,delta,ite_mul,mem_family]

/-! ## Rectangle counts with multiplicity two on loops -/

def step (a x : ℤ) : ℤ := if a ≤ x then 1 else 0

def form (D : Rows) (f g : ℤ → ℤ) : ℤ :=
  (D.map fun x ↦ f x.u * g x.v + f x.v * g x.u).sum

def rect (D : Rows) (a b : ℤ) : ℤ := form D (step a) (step b)
def cost (D : Rows) : ℤ := (D.map fun x ↦ x.u * x.v).sum

def Precedes (D S : Rows) : Prop := ∀ a b, rect D a b ≤ rect S a b

structure Least (I : Columns) (D : Rows) : Prop where
  supp : Support I D
  le : ∀ S, Support I S → Precedes D S

theorem form_symm (D : Rows) (f g : ℤ → ℤ) : form D f g = form D g f := by
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro x _
  ring

theorem rect_symm (D : Rows) (a b : ℤ) : rect D a b = rect D b a := form_symm _ _ _

@[simp] theorem form_zero (f g) : form 0 f g = 0 := by simp [form]
@[simp] theorem form_cons (x : Angular.Row) (D : Rows) (f g) :
    form (x ::ₘ D) f g = f x.u * g x.v + f x.v * g x.u + form D f g := by simp [form]

@[simp] theorem rect_zero (a b : ℤ) : rect 0 a b = 0 := form_zero _ _
@[simp] theorem rect_cons (x : Angular.Row) (D : Rows) (a b) :
    rect (x ::ₘ D) a b = step a x.u * step b x.v + step a x.v * step b x.u + rect D a b :=
  form_cons _ _ _ _

theorem rect_pair (x y : ℤ) (D : Rows) (a b) :
    rect (pair x y ::ₘ D) a b = step a x * step b y + step a y * step b x + rect D a b := by
  rw [rect_cons]
  rcases le_total y x with h|h <;> simp [pair,h,add_comm]

theorem form_sub (D : Rows) (f g h : ℤ → ℤ) :
    form D (fun x ↦ f x - g x) h = form D f h - form D g h := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih => simp only [form_cons,ih]; ring

theorem step_diff (a : ℤ) :
    (fun x ↦ step a x - step (a+1) x) = fun x ↦ if x = a then 1 else (0:ℤ) := by
  funext x
  unfold step
  split_ifs <;> omega

theorem form_atom (D : Rows) (z : Angular.Row) :
    form D (fun x ↦ if x = z.u then 1 else 0) (fun x ↦ if x = z.v then 1 else 0) =
      (D.count z:ℤ) * (if z.u = z.v then 2 else 1) := by
  induction D using Multiset.induction_on with
  | empty => simp
  | @cons x D ih =>
    rw [form_cons,ih,Multiset.count_cons]
    have := x.valid
    have hz := z.valid
    by_cases he : x = z
    · subst x
      by_cases h : z.u = z.v <;> simp [h,Ne.symm,eq_comm] <;> ring
    have h' (h : x.u = z.u) (g : x.v = z.v) := he (Angular.Row.ext h g)
    have h₁ : x.u ≠ z.u ∨ x.v ≠ z.v := or_iff_not_imp_left.mpr fun h ↦ h' (not_not.mp h)
    have hn : x.u ≠ z.v ∨ x.v ≠ z.u := by omega
    rw [if_neg (Ne.symm he)]
    rcases h₁ with h|h <;> rcases hn with g|g <;> simp [h,g]

theorem difference (D : Rows) (z : Angular.Row) :
    rect D z.u z.v - rect D (z.u+1) z.v -
      (rect D z.u (z.v+1) - rect D (z.u+1) (z.v+1)) =
      (D.count z:ℤ) * (if z.u = z.v then 2 else 1) := by
  unfold rect
  rw [← form_sub,← form_sub,step_diff,form_symm,form_symm D _ (step (z.v+1)),
    ← form_sub,step_diff,form_symm,form_atom]

theorem Precedes.antisymm (h : Precedes D S) (g : Precedes S D) : D = S := by
  have hr a b := le_antisymm (h a b) (g a b)
  apply Multiset.ext.mpr
  intro z
  have he := difference D z
  simp only [hr,difference] at he
  split_ifs at he <;> omega

theorem Least.unique (h : Least I D) (g : Least I S) : D = S :=
  (h.le _ g.supp).antisymm (g.le _ h.supp)

/-! ## A cost function strictly increasing for the rectangle order -/

theorem sum_step {x : ℤ} (h : a ≤ x ∧ x ≤ b) :
    ∑ i ∈ Ioc a b, step i x = x-a := by
  have he : (Ioc a b).filter (· ≤ x) = Ioc a x := by
    ext y
    simp only [mem_filter,mem_Ioc]
    omega
  unfold step
  rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_one,Int.card_Ioc]
  omega

@[simp] theorem cost_zero : cost 0 = 0 := by simp [cost]
@[simp] theorem cost_cons (x : Angular.Row) (D : Rows) :
    cost (x ::ₘ D) = x.u * x.v + cost D := by simp [cost]
theorem cost_add (D S : Rows) : cost (D + S) = cost D + cost S := by simp [cost]

theorem sum_rect (D : Rows) (h : ∀ x ∈ endpoints D, a ≤ x ∧ x ≤ b) :
    ∑ i ∈ Ioc a b, ∑ j ∈ Ioc a b, rect D i j =
      2 * (cost D - a * (endpoints D).sum + (D.card:ℤ) * a^2) := by
  induction D using Multiset.induction_on with
  | empty => simp [endpoints]
  | @cons x D ih =>
    rw [ends_cons] at h ⊢
    simp only [Multiset.forall_mem_cons] at h
    simp only [rect_cons,sum_add_distrib,← mul_sum,sum_step h.1,sum_step h.2.1,
      ← sum_mul,ih h.2.2,cost_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    ring

theorem bound_rect (D : Rows) (u v : ℤ) :
    ∃ a b, u ∈ Ioc a b ∧ v ∈ Ioc a b ∧ (∀ x ∈ endpoints D, a ≤ x ∧ x ≤ b) := by
  let Z := insert u (insert v (endpoints D).toFinset)
  obtain ⟨r,hr⟩ := Z.finite_toSet.bddBelow
  obtain ⟨s,hs⟩ := Finset.exists_le Z
  have h (x) (hx : x ∈ Z) : x ∈ Ioc (r-1) s := mem_Ioc.mpr ⟨by have := hr hx; omega,hs _ hx⟩
  exact ⟨_,_,h u (by simp [Z]),h v (by simp [Z]),fun x hx ↦
    ⟨(mem_Ioc.mp (h x (by simp [Z,hx]))).1.le,hs x (by simp [Z,hx])⟩⟩

theorem Precedes.eq_of_cost (h : Precedes D S) (he : endpoints D = endpoints S)
    (hc : cost S ≤ cost D) : D = S := by
  have hn := congrArg Multiset.card he
  simp [endpoints] at hn
  have hn' : D.card = S.card := by omega
  apply h.antisymm
  intro u v
  obtain ⟨l,r,hu,hv,hd⟩ := bound_rect D u v
  have hs : ∀ x ∈ endpoints S, l ≤ x ∧ x ≤ r := he ▸ hd
  have hh (i) (_ : i ∈ Ioc l r) := sum_le_sum (s := Ioc l r) (fun j _ ↦ h i j)
  have hle := sum_le_sum hh
  have heq := le_antisymm hle (by rw [sum_rect D hd,sum_rect S hs,he,hn']; omega)
  have heq' := (sum_eq_sum_iff_of_le hh).mp heq u hu
  exact ((sum_eq_sum_iff_of_le fun j _ ↦ h u j).mp heq' v hv).ge

theorem Least.cost_lt (h : Least I D) (g : Support I S) (hn : D ≠ S) : cost D < cost S :=
  lt_of_not_ge fun hc ↦ hn ((h.le _ g).eq_of_cost (h.supp.ends.symm.trans g.ends) hc)

theorem step_nonneg (a x : ℤ) : 0 ≤ step a x := by unfold step; split <;> simp

theorem rect_nonneg (D : Rows) (a b) : 0 ≤ rect D a b := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons x D ih =>
    rw [rect_cons]
    exact add_nonneg (add_nonneg (mul_nonneg (step_nonneg _ _) (step_nonneg _ _))
      (mul_nonneg (step_nonneg _ _) (step_nonneg _ _))) ih

/-! ## The two consequences needed from character theory -/

structure Criterion : Prop where
  classify : ∀ {p q : ℕ} {D : Rows} {I : Columns} {w : Column} {k : ℤ}
    (G : UnitaryPair p q), D.card = q → Square q I → entries I = endpoints D →
    Cover p q I w k → (Produces G (I ++ [w]) D k ↔ Least I D)
  exists_of_support : ∀ {D : Rows} {I : Columns}, Admissible I → Support I D → ∃ S, Least I S

theorem Least.gives (h : Least I D) (A : Criterion) (ha : Admissible I) : Gives D I := by
  have hs : Square D.card I := ⟨h.supp.sig,ha⟩
  refine ⟨hs,h.supp.ends,?_⟩
  intro p q w k he hw G
  exact (A.classify G he (he ▸ hs) h.supp.ends hw).mpr h

theorem Criterion.least (A : Criterion) (hg : Gives D I) : Least I D := by
  obtain ⟨R⟩ := Wings.exists_for 0 D.card 0 I
  obtain ⟨G⟩ := Upq.External.standardPair (0+2*R.m) D.card
  exact (A.classify G rfl hg.toSquare hg.labels R.cover).mp (hg.big rfl R.cover G)

theorem Criterion.uniform (A : Criterion) : Aq.Uniform := by
  intro D I p q w k G he hs hd hw hp
  exact ((A.classify G he hs hd hw).mp hp).gives A hs.adm

theorem Criterion.witness (A : Criterion) (hg : Gives D I) :
    ∃ s : Table D.card, Matches I s ∧ labels s = D :=
  (A.least hg).supp.matches

theorem empty_least : Least [] 0 := by
  let w : Table 0 := fun _ ↦ (0,0)
  have he {α : Type} [Fintype α] [IsEmpty α] {β : Type} (f : α → β) : enum f = 0 :=
    Multiset.card_eq_zero.mp (by simp)
  have hf : Fits (opens 0 []) (w ∘ (1 : Perm (Pos 0))) :=
    ⟨he _,fun i ↦ Fin.elim0 i⟩
  refine ⟨⟨0,w,he _,?_⟩,?_⟩
  · rw [coeff,moment,Fintype.sum_subsingleton _ (1 : Perm (Pos 0)),summand,if_pos hf]
    simp [delta,labels,he]
  intro S _ a b
  rw [rect_zero]
  exact rect_nonneg _ _ _

theorem Criterion.empty (A : Criterion) : Gives 0 [] :=
  empty_least.gives A (by simp [Admissible])

end Upq.Aq.Pf

end
