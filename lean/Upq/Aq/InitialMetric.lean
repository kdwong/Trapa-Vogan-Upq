import Upq.Aq.ExteriorPieri
import Upq.Determinant

/-! # The alternating line on a prescribed set of coordinates -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {A B : Order n} {L M : Space n} {D R : Rows}
  {u v γ : Weight n} {t z : ℝ} {a b : ℤ}

section
variable {I J : Indices d n} {x : (L.power d).V}

namespace Space

open scoped Classical in
def orientation (I J : Indices d n) : ℂ :=
  ∑ σ : Perm (Fin d), if J = I ∘ σ then parity σ else 0

theorem orientation_perm (hi : Function.Injective I) (σ : Perm (Fin d)) :
    orientation I (I ∘ σ) = parity σ := by
  classical
  unfold orientation
  rw [sum_eq_single σ,if_pos rfl]
  · intro τ _ ht
    exact if_neg fun e ↦ ht (Equiv.ext (fun i ↦ hi (congrFun e.symm i)))
  · simp

theorem orientation_vanish (h : ∀ σ : Perm (Fin d), J ≠ I ∘ σ) :
    orientation I J = 0 := sum_eq_zero fun σ _ ↦ if_neg (h σ)

theorem orientation_swap (hi : Function.Injective I) (J : Indices d n)
    {i j : Fin d} (h : i ≠ j) : orientation I (J ∘ swap i j) = -orientation I J := by
  by_cases he : ∃ σ : Perm (Fin d), J = I ∘ σ
  · obtain ⟨σ,rfl⟩ := he
    change orientation I (I ∘ (σ * swap i j : Perm (Fin d))) = _
    rw [orientation_perm hi,orientation_perm hi,parity_mul,parity_swap h,mul_neg_one]
  push Not at he
  rw [orientation_vanish he,neg_zero]
  apply orientation_vanish
  intro σ hσ
  apply he (σ * swap i j)
  funext k
  exact (show J k = J (swap i j (swap i j k)) by simp).trans (congrFun hσ (swap i j k))

theorem orientation_out {k : Fin d} (h : J k ∉ Set.range I) : orientation I J = 0 := by
  apply orientation_vanish
  rintro σ rfl
  exact h ⟨_,rfl⟩

def theta (L : Space n) (I : Indices d n) : L.V →ₗ[ℂ] (L.power d).V :=
  L.fill (fun J ↦ orientation I J • LinearMap.id)

theorem theta_entry (L : Space n) (I J : Indices d n) (v : L.V) :
    L.entry J (L.theta I v) = orientation I J • v := by rw [theta,entry_fill]; rfl

theorem theta_principal (hi : Function.Injective I) (v : L.V) : L.entry I (L.theta I v) = v := by
  have e : orientation I I = 1 := (orientation_perm hi 1).trans parity_one
  rw [theta_entry,e,one_smul]

theorem theta_signed (hi : Function.Injective I) (v : L.V) : L.Signed (d := d) (-1) (L.theta I v) := by
  intro i j h
  apply L.entries_ext
  intro J
  rw [map_smul,entry_shuffle,theta_entry,theta_entry,orientation_swap hi J h]
  simp

theorem Supported.equality (hs : L.Signed (d := d) (-1) x)
    (ht : L.Supported (m := d) I x) (hi : Function.Injective I) :
    x = L.theta I (L.entry I x) := by
  apply L.entries_ext
  intro J
  rw [theta_entry]
  by_cases he : ∃ σ : Perm (Fin d), J = I ∘ σ
  · obtain ⟨σ,rfl⟩ := he
    rw [orientation_perm hi,← L.entry_shuffle,hs.permuted,map_smul]
  push Not at he
  rw [orientation_vanish he,zero_smul]
  by_contra hne
  choose f hf using ht J hne
  have hj : Function.Injective J := by by_contra hh; exact hne (hs.repeated hh)
  have hf' : Function.Injective f := fun i j e ↦ hj (by rw [← hf i,← hf j,e])
  exact he (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf')) (funext hf).symm

theorem theta_pair (L : Space n) (I : Indices d n)
    {x : (L.power d).V} (hs : L.Signed (d := d) (-1) x) (v : L.V) :
    ⟪x,L.theta I v⟫_ℂ = (Fintype.card (Perm (Fin d)):ℂ) * ⟪L.entry I x,v⟫_ℂ := by
  classical
  rw [L.power_inner]
  simp only [theta_entry,inner_smul_right,orientation,sum_mul]
  rw [sum_comm]
  have he (σ : Perm (Fin d)) :
      (∑ J, (if J = I ∘ σ then parity σ else 0) * ⟪L.entry J x,v⟫_ℂ) = ⟪L.entry I x,v⟫_ℂ := by
    rw [sum_eq_single_of_mem (I ∘ σ) (mem_univ _) (fun j _ h ↦ by rw [if_neg h,zero_mul]),if_pos rfl,
      ← L.entry_shuffle,hs.permuted,map_smul]
    rcases parity_cases σ with h|h <;> simp [h]
  simp_rw [he]
  rw [sum_const,card_univ,nsmul_eq_mul]

end Space
end

/-! ## The comparison of the two multiplicity spaces in (97) -/

abbrev Space.minus (L : Space n) := L.twist (-1)
abbrev Space.source (L : Space n) (d : ℕ) := L.minus.power d

namespace Order.Shift

section
variable {S : Shift A B a d} {x y : (L.source d).V} {v w : L.V} {c : ℝ}

theorem translate_angle (S : Shift A B a d) : translate B.γ (-1) = A.γ - boxes S.I := by
  rw [S.angle]
  funext i
  simp only [translate,increased,Pi.sub_apply]
  omega

theorem simple (S : Shift A B a d) (hl : L.Simple B.γ) :
    L.minus.Simple (A.γ - boxes S.I) := by
  rw [← S.translate_angle]
  exact hl.twist (-1)

theorem target_weight (S : Shift A B a d) (v : L.V) :
    v ∈ L.minus.weight (A.γ - boxes S.I) ↔ v ∈ L.weight B.γ := by
  rw [← S.translate_angle]
  exact L.twist_weight (-1) _ _

def form (A : Order n) (L : Space n) (a : ℤ) (d : ℕ) : Module.End ℂ (L.source d).V :=
  A.H (L.source d) * A.fused L.minus a (-1) d

theorem form_apply (A : Order n) (L : Space n) (a : ℤ) (d : ℕ) (x : (L.source d).V) :
    form A L a d x = A.H (L.source d) (A.fused L.minus a (-1) d x) := rfl

structure Linked (S : Shift A B a d) (L : Space n) (x : (L.source d).V) (v : L.V) : Prop where
  source : A.Generated (L.source d) x
  signed : L.minus.Signed (d := d) (-1) x
  target : B.Generated L v
  same : S.X.f (L.source d) (A.fused L.minus a (-1) d x) =
    L.minus.theta S.I (S.Y.f L v)

theorem Linked.zero (S : Shift A B a d) (L : Space n) : S.Linked L 0 0 :=
  ⟨.zero _,fun _ _ _ ↦ by simp,.zero _,by simp⟩

theorem Linked.add (h : S.Linked L x v) (k : S.Linked L y w) : S.Linked L (x+y) (v+w) := by
  refine ⟨.add h.source k.source,?_,.add h.target k.target,?_⟩
  · intro i j hij
    rw [map_add,smul_add,h.signed i j hij,k.signed i j hij]
  · rw [map_add,map_add,h.same,k.same,map_add,map_add]

theorem Linked.smul (h : S.Linked L x v) (z : ℂ) : S.Linked L (z • x) (z • v) := by
  refine ⟨.smul z h.source,h.signed.scale _,.smul z h.target,?_⟩
  rw [map_smul,map_smul,h.same,map_smul,map_smul]

def comparison (S : Shift A B a d) (L : Space n) (c : ℝ) : Submodule ℂ L.V where
  carrier := {v | ∃ x, S.Linked L x v ∧ ∀ y w, S.Linked L y w →
    ⟪form A L a d y,x⟫_ℂ = (c:ℂ) * ⟪B.H L w,v⟫_ℂ}
  zero_mem' := ⟨0,.zero _ _,by simp⟩
  add_mem' := by
    rintro v w ⟨x,hx,he⟩ ⟨y,hy,hf⟩
    exact ⟨x+y,hx.add hy,fun p q h ↦ by
      rw [inner_add_right,inner_add_right,he p q h,hf p q h,mul_add]⟩
  smul_mem' := by
    rintro c v ⟨x,hx,he⟩
    exact ⟨c • x,hx.smul c,fun p q h ↦ by
      rw [inner_smul_right,inner_smul_right,he p q h,mul_left_comm]⟩

theorem nonnegative (ha : A.Presents D) (hp : Opposition.positive D)
    (ht : Opposition.polynomial D a) (hl : L.Rational) (hc : 0 < c)
    (hv : v ∈ S.comparison L c) : 0 ≤ (⟪B.H L v,v⟫_ℂ).re := by
  obtain ⟨x,hx,he⟩ := hv
  have hh := lemma74 ha (hl.twist (-1)) hp ht (.inr rfl) hx.source.weight hx.signed
  rw [← form_apply,he _ _ hx,Complex.re_ofReal_mul] at hh
  exact nonneg_of_mul_nonneg_right hh hc
end

section
/-! ## A positive normalization on the initial compact type -/

variable {x y : (L.source d).V} {v w : L.V} {c : ℝ}

open scoped ComplexConjugate

variable (S : Shift A B a d) (ha : A.Presents D) (hp : Opposition.positive D)
    (ht : Opposition.polynomial D a) (hl : L.Simple B.γ)
include S ha hl

theorem initial_pair (hx : x ∈ (L.source d).weight A.γ)
    (hk : ∀ i j, i < j → (L.source d).E i j x = 0) (hy : S.Linked L y w) :
    ⟪form A L a d y,x⟫_ℂ = ⟪L.minus.theta S.I w,x⟫_ℂ := by
  have hr := (hl.rational.twist (-1)).power d
  have hw := hy.target.weight
  rw [form_apply,hermitian ha hr (fused_weight (hl.rational.twist (-1)) hy.source.weight a (-1)) hx,
    fixes_highest ha hr hx hk,← inner_conj_symm _ x,← S.X.projection hr x hx hk,
    hy.same,S.Y.fixes hl.rational _ hw (hl.kill_highest hw),inner_conj_symm]

include hp ht in
theorem initial_nonzero (hx : x ∈ (L.source d).weight A.γ)
    (hs : L.minus.Signed (d := d) (-1) x)
    (hk : ∀ i j, i < j → (L.source d).E i j x = 0) (hn : x ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ⟪form A L a d x,x⟫_ℂ = (t:ℂ) := by
  have hr := hl.rational.twist (-1)
  have h := exterior_coefficient ha S.old S.marks (S.simple hl) hx hs hk hn
  have h' : ⟪form A L a d x,x⟫_ℂ ≠ 0 := by
    rw [form_apply,fused_hermitian ha hr hp ht (.inr rfl) hx hx hs hs,
      ← hermitian ha (hr.power d) hx (fused_weight hr hx _ _),fixes_highest ha (hr.power _) hx hk]
    exact h
  have he : ((⟪form A L a d x,x⟫_ℂ).re:ℂ) = ⟪form A L a d x,x⟫_ℂ := by
    rw [← Complex.conj_eq_iff_re,inner_conj_symm,form_apply]
    exact (fused_hermitian ha hr hp ht (.inr rfl) hx hx hs hs).symm
  refine ⟨_,lt_of_le_of_ne (lemma74 ha hr hp ht (.inr rfl) hx hs) ?_,he.symm⟩
  exact fun e ↦ h' (he.symm.trans (by erw [← e,Complex.ofReal_zero]))

include hp ht in
theorem initial (hb : B.Presents R) :
    ∃ c : ℝ, 0 < c ∧ ∃ v ∈ L.weight B.γ, v ≠ 0 ∧ v ∈ S.comparison L c := by
  have hr := hl.rational.twist (-1)
  obtain ⟨x,hx,hn,hs,hk⟩ := exterior_pieri ha.2.1 S.marks.ordered (S.simple hl)
  obtain ⟨t,ht',he⟩ := S.initial_nonzero ha hp ht hl hx hs hk hn
  have hg := Generated.of_highest ha (hr.power d) hx hk
  let q := S.X.f (L.source d) (A.fused L.minus a (-1) d x)
  let v := L.minus.entry S.I q
  have hv : v ∈ L.weight B.γ := (S.target_weight _).mp
    (entry_weight (S.X.weight (hr.power d) _ (fused_weight hr hx _ _)) _)
  have hlk : S.Linked L x v := by
    refine ⟨hg,hs,.lowest hl hv,?_⟩
    rw [S.Y.fixes hl.rational _ hv (hl.kill_highest hv)]
    exact Supported.equality (S.X.signed hr (fused_symmetry ha hr hp ht (.inr rfl) hx hs))
      (S.support ha hr hp ht hg hs) S.marks.ordered.injective
  have htq := S.initial_pair ha hl hx hk hlk
  have hv₀ : v ≠ 0 := by
    intro e
    rw [e,map_zero,inner_zero_left,he] at htq
    exact ht'.ne' (by exact_mod_cast htq)
  have hf : 0 < ‖v‖^2 := pow_pos (norm_pos_iff.mpr hv₀) _
  refine ⟨t / ‖v‖^2,div_pos ht' hf,v,hv,hv₀,x,hlk,?_⟩
  intro y w hh
  obtain ⟨z,hz⟩ := hl.highest_multiple hv hv₀ hh.target.weight
  rw [S.initial_pair ha hl hx hk hh,hz,map_smul,inner_smul_left,← htq,he,
    map_smul,fixes_highest hb hl.rational hv (hl.kill_highest hv),inner_smul_left,
    inner_self_eq_norm_sq_to_K,mul_left_comm,Complex.ofReal_div,Complex.ofReal_pow]
  congr 1
  symm
  apply div_mul_cancel₀
  exact_mod_cast hf.ne'
end

end Order.Shift

end Upq.Angular

end
