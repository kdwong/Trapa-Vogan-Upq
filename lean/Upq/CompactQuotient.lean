import Upq.CompactPrimitive
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Highest weights modulo a stable subspace -/

noncomputable section
open Finset Submodule
namespace Upq.Compact.Split
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {E : Action p q V} {S W : Submodule ℂ V} {x : V}

/-- Separate simultaneous eigenvectors in a finite sum by subtracting
one eigenvalue at a time. The separating operators preserve S. -/
lemma separate {ι : Type} (D : ι → Module.End ℂ V)
    (hs : ∀ i y, y ∈ S → D i y ∈ S) {A : Set V}
    (ha : ∀ y ∈ A, ∃ a : ι → ℂ, ∀ i, D i y = a i • y)
    (hx : x ∈ span ℂ A) (h : x ∈ S) (hn : x ∉ W) :
    ∃ (a : ι → ℂ) (y : V), y ∈ S ∧ y ∉ W ∧
      y ∈ span ℂ {z | z ∈ A ∧ ∀ i, D i z = a i • z} := by
  classical
  obtain ⟨t,ht,hxt⟩ := mem_span_finite_of_mem_span hx
  clear hx
  have hx := hxt
  clear hxt
  induction t using Finset.strongInductionOn generalizing x with
  | _ t ih =>
    by_cases ht' : ∃ a : ι → ℂ, ∀ z ∈ t, ∀ i, D i z = a i • z
    · obtain ⟨a,ha⟩ := ht'
      exact ⟨a,x,h,hn,span_mono (show (↑t : Set V) ⊆ {z | z ∈ A ∧ ∀ i, D i z = a i • z} from
        fun z hz ↦ ⟨ht hz,ha z hz⟩) hx⟩
    push Not at ht'
    obtain ⟨u,hu⟩ := t.nonempty_iff_ne_empty.mpr (by
      rintro rfl; simpa using ht' 0)
    obtain ⟨a,hau⟩ := ha u (ht hu)
    obtain ⟨v,hv,i,hi⟩ := ht' a
    obtain ⟨b,hbv⟩ := ha v (ht hv)
    have ne : b i ≠ a i := fun e ↦ hi (e ▸ hbv i)
    have aux (z : V) (hz : z ∈ t) (c : ℂ) (hc : D i z = c • z)
        (hh : D i x - c • x ∉ W) :
        ∃ (a : ι → ℂ) (y : V), y ∈ S ∧ y ∉ W ∧
          y ∈ span ℂ {z | z ∈ A ∧ ∀ i, D i z = a i • z} := by
      refine ih (t.erase z) (erase_ssubset hz) (S.sub_mem (hs i x h) (S.smul_mem c h)) hh
        (fun _ he ↦ ht (mem_of_mem_erase he)) ?_
      let F := D i - c • LinearMap.id
      change F x ∈ _
      apply (show span ℂ (↑t : Set V) ≤ (span ℂ (↑(t.erase z) : Set V)).comap F from ?_) hx
      refine span_le.mpr fun w hw ↦ ?_
      change D i w - c • w ∈ span ℂ (↑(t.erase z) : Set V)
      by_cases e : w = z
      · rw [e,hc,sub_self]; exact zero_mem _
      obtain ⟨d,hd⟩ := ha w (ht hw)
      rw [hd,← sub_smul]
      exact smul_mem _ _ (subset_span (mem_erase.mpr ⟨e,hw⟩))
    by_cases h₁ : D i x - a i • x ∈ W
    · apply aux v hv _ (hbv i)
      intro h₂
      have h₃ := W.sub_mem h₁ h₂
      rw [sub_sub_sub_cancel_left,← sub_smul] at h₃
      exact hn ((W.smul_mem_iff (sub_ne_zero.mpr ne)).mp h₃)
    exact aux u hu _ (hau i) h₁

def eig {ι : Type} (D : ι → Module.End ℂ V) (a : ι → ℂ) : Submodule ℂ V :=
  ⨅ i, (D i).eigenspace (a i)

lemma mem_eig {ι : Type} {D : ι → Module.End ℂ V} {a : ι → ℂ} :
    x ∈ eig D a ↔ ∀ i, D i x = a i • x := by
  simp only [eig,mem_iInf,Module.End.mem_eigenspace_iff]

lemma weight_part {ι : Type} (D : ι → Module.End ℂ V) {A : Set V}
    (ha : ∀ y ∈ A, ∃ a : ι → ℂ, ∀ i, D i y = a i • y)
    (hx : x ∈ span ℂ A) {a : ι → ℂ} (h : ∀ i, D i x = a i • x) :
    x ∈ span ℂ {z | z ∈ A ∧ ∀ i, D i z = a i • z} := by
  by_contra hn
  have hs : ∀ i y, y ∈ eig D a → D i y ∈ eig D a := by
    intro i y hy
    rw [mem_eig.mp hy i]
    exact smul_mem _ _ hy
  obtain ⟨b,y,hy,hny,hb⟩ := separate D hs ha hx (mem_eig.mpr h) hn
  have hyb : y ∈ eig D b := (span_le.mpr (fun _ hz ↦ mem_eig.mpr hz.2)) hb
  have hne : y ≠ 0 := fun e ↦ hny (e.symm ▸ zero_mem _)
  have he : a = b := funext fun i ↦ smul_left_injective ℂ hne
    ((mem_eig.mp hy i).symm.trans (mem_eig.mp hyb i))
  exact hny (he.symm ▸ hb)

abbrev Row (p q : ℕ) := Index p q → ℝ
def wt (E : Action p q V) (r : Row p q) (v : V) :=
  ∀ i, E i i v = (r i : ℂ) • v

def moveBy (r : Row p q) (a b : Index p q) : Row p q :=
  fun i ↦ r i + (if i = a then 1 else 0) - (if i = b then 1 else 0)

lemma shift (h : Rational E) {r : Row p q} (hx : wt E r x) {a b : Index p q}
    (e : sign a = sign b) : wt E (moveBy r a b) (E a b x) := by
  intro i
  rw [sub_eq_iff_eq_add.mp (h.bracket i i a b rfl e x),hx,map_smul]
  unfold moveBy
  split_ifs <;> subst_vars <;> simp [*,add_smul,sub_smul] <;> abel

def quotient (E : Action p q V) (h : Stable E W) : Action p q (V ⧸ W) :=
  fun i j ↦ if e : sign i = sign j then W.mapQ W (E i j) (fun x hx ↦ h i j e x hx) else 0

lemma quotient_apply (h : Stable E W) {i j : Index p q} (e : sign i = sign j) (v : V) :
    quotient E h i j (W.mkQ v) = W.mkQ (E i j v) := by
  rw [quotient,dif_pos e]; rfl

lemma quotient_rat (hr : Rational E) (h : Stable E W) : Rational (quotient E h) := by
  constructor
  · intro i j k l e f x
    obtain ⟨v,rfl⟩ := W.mkQ_surjective x
    rw [quotient_apply h e,quotient_apply h f,quotient_apply h f,quotient_apply h e,
      ← map_sub,hr.bracket _ _ _ _ e f,map_sub]
    congr 1
    · split
      · subst j; rw [quotient_apply h (e.trans f)]
      · rw [map_zero]
    · split
      · subst i; rw [quotient_apply h (f.trans e)]
      · rw [map_zero]
  · intro x
    obtain ⟨v,rfl⟩ := W.mkQ_surjective x
    obtain ⟨U,hu,hs,hf⟩ := hr.finite v
    refine ⟨U.map W.mkQ,mem_map_of_mem hu,?_,Module.Finite.map _ _⟩
    rintro i j e _ ⟨y,hy,rfl⟩
    rw [quotient_apply h e]
    exact mem_map_of_mem (hs i j e y hy)
  · intro x
    obtain ⟨v,rfl⟩ := W.mkQ_surjective x
    apply (show span ℂ {x | IntegralVector E x} ≤ (span ℂ {x | IntegralVector (quotient E h) x}).comap W.mkQ from ?_) (hr.integral v)
    refine span_le.mpr ?_
    rintro y ⟨z,hz⟩
    change W.mkQ y ∈ span ℂ {x | IntegralVector (quotient E h) x}
    exact subset_span ⟨z,fun i ↦ by rw [quotient_apply h rfl,hz i,map_smul]⟩

def idx : Index p q → ℕ := Sum.elim Fin.val Fin.val

lemma idx_lt {i j : Index p q} (h : Precedes i j) (ne : i ≠ j) : idx i < idx j := by
  cases i <;> cases j <;> try exact False.elim h
  all_goals exact Fin.lt_def.mp (lt_of_le_of_ne h (fun e ↦ ne (by rw [e])))

def UpperStable (E : Action p q V) (S : Submodule ℂ V) :=
  ∀ i j, Precedes i j → ∀ x ∈ S, E i j x ∈ S

lemma highest_mod (hr : Rational E) (hs : UpperStable E S) (hw : Stable E W) (hn : ¬ S ≤ W) :
    ∃ (μ : Dominant p q) (v : V), v ∈ S ∧ v ∉ W ∧ wt E (entry μ.val) v ∧
      ∀ i j, Precedes i j → i ≠ j → E i j v ∈ W := by
  classical
  obtain ⟨v,hv,hnv⟩ := Set.not_subset.mp (show ¬ (S : Set V) ⊆ W from hn)
  obtain ⟨a,y,hy,hny,hya⟩ := separate (fun i ↦ E i i) (fun i ↦ hs i i (by cases i <;> exact le_rfl))
    (fun z (hz : IntegralVector E z) ↦ by
      obtain ⟨r,he⟩ := hz; exact ⟨fun i ↦ (r i : ℂ),he⟩) (hr.integral v) hv hnv
  have hey : y ∈ eig (fun i ↦ E i i) a := (span_le.mpr (fun _ hz ↦ mem_eig.mpr hz.2)) hya
  have he : ∃ r : Index p q → ℤ, ∀ i, a i = (r i : ℂ) := by
    by_contra he
    apply hny
    refine (span_le.mpr ?_) hya
    rintro z ⟨⟨r,hr⟩,hz⟩
    by_cases e : z = 0
    · rw [e]; exact zero_mem _
    exact False.elim (he ⟨r,fun i ↦ smul_left_injective ℂ e ((hz i).symm.trans (hr i))⟩)
  obtain ⟨r,he⟩ := he
  obtain ⟨U,hu,hU,fu⟩ := hr.finite y
  let A := {z : Index p q → ℤ | ∃ x ∈ S, x ∈ U ∧ x ∉ W ∧ ∀ i, E i i x = (z i : ℂ) • x}
  have hf : A.Finite := by
    let D (i : Index p q) : Module.End ℂ U := (E i i).restrict (hU i i rfl)
    have ht (i) : {a : ℤ | (D i).HasEigenvalue (a : ℂ)}.Finite :=
      (D i).finite_hasEigenvalue.preimage (Int.cast_injective (α := ℂ)).injOn
    refine (Set.Finite.pi' ht).subset ?_
    rintro z ⟨x,_,hx,hnx,hz⟩ i
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := (⟨x,hx⟩ : U))
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (Subtype.ext (hz i)),?_⟩)
    intro e; apply hnx; rw [show x = 0 from congrArg Subtype.val e]; exact zero_mem _
  have ha : A.Nonempty := ⟨r,y,hy,hu,hny,fun i ↦ by rw [← he]; exact mem_eig.mp hey i⟩
  let f (z : Index p q → ℤ) := ∑ i, (idx i : ℤ) * z i
  obtain ⟨z,⟨x,hx,hxu,hxn,hz⟩,hm⟩ := Set.exists_min_image A f hf ha
  have hk (i j) (h : Precedes i j) (ne : i ≠ j) : E i j x ∈ W := by
    by_contra h₀
    let d (a k : Index p q) : ℤ := if k = a then 1 else 0
    have hd (a) : ∑ k, (idx k : ℤ) * d a k = idx a := by simp [d]
    have e := same_row h
    have hu : (fun k ↦ z k + d i k - d j k) ∈ A := by
      refine ⟨_,hs _ _ h x hx,hU _ _ e x hxu,h₀,fun k ↦ ?_⟩
      rw [sub_eq_iff_eq_add.mp (hr.bracket k k i j rfl e x),hz,map_smul]
      unfold d
      split_ifs <;> subst_vars <;> simp [*,add_smul,sub_smul] <;> abel
    have ht := hm _ hu
    simp only [f,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,hd] at ht
    have := idx_lt h ne
    omega
  have hd (i j) (h : Precedes i j) : z j ≤ z i := by
    by_cases e : i = j
    · rw [e]
    have hv : W.mkQ x ≠ 0 := fun e ↦ hxn ((Submodule.Quotient.mk_eq_zero W).mp e)
    have hu (k) : quotient E hw k k (W.mkQ x) = ((z k : ℝ) : ℂ) • W.mkQ x := by
      rw [quotient_apply hw rfl,hz,map_smul,Complex.ofReal_intCast]
    have ht := (quotient_rat hr hw).primitive_le hv (same_row h) e (hu i) (hu j)
      (by rw [quotient_apply hw (same_row h)]; exact (Submodule.Quotient.mk_eq_zero W).mpr (hk i j h e))
    exact_mod_cast ht
  refine ⟨⟨⟨fun i ↦ z (.inl i),fun i ↦ z (.inr i)⟩,?_,?_,?_,?_⟩,x,hx,hxn,?_,hk⟩
  · intro i j hij; exact Int.cast_le.mpr (hd (.inl i) (.inl j) hij)
  · intro i j hij; exact Int.cast_le.mpr (hd (.inr i) (.inr j) hij)
  · exact fun i ↦ ⟨_,rfl⟩
  · exact fun i ↦ ⟨_,rfl⟩
  · intro i; cases i <;> simp [hz]

end Upq.Compact.Split
