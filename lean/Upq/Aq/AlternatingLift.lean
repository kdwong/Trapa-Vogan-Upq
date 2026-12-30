import Upq.Aq.SelectedBlock
import Upq.FusedSymmetry

/-! # The kernel of a signed map and the generated alternating tensors -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {A B : Order n} {L M : Space n} {D R : Rows}
  {u v γ : Weight n} {t z : ℝ} {a b : ℤ}
variable {I J : Indices d n} {x : (L.power d).V}

namespace Order

variable {σ : Perm (Fin n)}

def SignedMap.kernel (X : A.SignedMap σ u v) : StableFamily A where
  vanishes L w := X.f L w = 0
  natural := by
    intro L M hl hm g hg w hw h
    rw [X.natural hl hm g hg,h,map_zero]
  lowest := by
    intro L hl w hw h
    rwa [X.fixes hl.rational w hw (hl.kill_highest hw)] at h
  auxiliary := by
    intro L hl w hw h
    rw [X.polynomial hl w hw,h,map_zero]

theorem SignedMap.radical (X : A.SignedMap σ u v) (ha : A.Presents D)
    (hl : L.Rational) {w : L.V} (hw : w ∈ L.weight A.γ) (h : X.f L w = 0) :
    A.H L w = 0 := X.kernel.radical ha hl hw h

theorem SignedMap.signed (X : A.SignedMap σ u v) (hl : L.Rational) (hs : L.Signed (d := d) (-1) x) :
    L.Signed (d := d) (-1) (X.f (L.power d) x) := by
  intro i j hij
  rw [← X.natural (hl.power d) (hl.power d) _ (L.shuffle_equiv _),← map_smul,hs i j hij]

theorem Generated.of_highest (ha : A.Presents D) (hl : L.Rational) {w : L.V}
    (hw : w ∈ L.weight A.γ) (hk : ∀ i j, i < j → L.E i j w = 0) : A.Generated L w := by
  by_cases h : w = 0
  · rw [h]; exact .zero _
  obtain ⟨U,hu⟩ := Space.External.simple ha.2.1
  obtain ⟨f,v,rfl⟩ := Space.External.highestCopy hu hl hw h hk
  apply Generated.natural hu.rational hl f.f f.equiv
  apply Generated.lowest hu
  intro i
  apply f.injective
  rw [← f.equiv,hw,map_smul]

theorem Generated.shuffle (hl : L.Rational) (hx : A.Generated (L.power d) x)
    (τ : Perm (Fin d)) : A.Generated (L.power d) (L.shuffle τ x) :=
  .natural (hl.power _) (hl.power _) _ (L.shuffle_equiv τ) hx

theorem Generated.position (hl : L.Rational) {x : (L.power (d+1)).V}
    (hx : A.Generated (L.power (d+1)) x) (i : Fin (d+1)) (z : ℝ) :
    A.Generated (L.power (d+1)) (A.position L i z x) := by
  rw [Order.position,Module.End.mul_apply,Module.End.mul_apply]
  exact Generated.shuffle hl (.auxiliary (hl.power d) z (hx.shuffle hl _)) _

theorem Generated.product (hl : L.Rational) {x : (L.power (d+1)).V}
    (hx : A.Generated (L.power (d+1)) x) (s : Fin (d+1) → ℝ) (l : List (Fin (d+1))) :
    A.Generated (L.power (d+1)) ((l.map fun i ↦ A.position L i (s i)).prod x) := by
  induction l with
  | nil => exact hx
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,Module.End.mul_apply]
    exact ih.position hl i _

theorem Generated.fused (hl : L.Rational) (hx : A.Generated (L.power d) x) (z ε : ℝ) :
    A.Generated (L.power d) (A.fused L z ε d x) := by
  cases d with
  | zero => exact hx
  | succ d =>
    rw [Order.fused,List.ofFn_eq_map]
    exact hx.product hl (fun i ↦ z + ε * i.val) _

theorem Generated.first (hl : L.Rational) {x : (L.power (d+1)).V}
    (hx : A.Generated (L.power (d+1)) x) (z ε : ℝ) :
    ∃ y, A.Generated (L.power d).defining y ∧
      A.fused L z ε (d+1) x = A.P (L.power d) z y := by
  rw [Order.fused,List.ofFn_succ,List.prod_cons,Module.End.mul_apply]
  rw [Order.position,show swap (0 : Fin (d+1)) 0 = 1 by ext; simp,
    Fin.val_zero,Nat.cast_zero,mul_zero,add_zero,Module.End.mul_apply,Module.End.mul_apply,
    L.shuffle_one,L.shuffle_one,List.ofFn_eq_map]
  have h := hx.product hl (fun i ↦ z + ε * i.val) ((List.finRange d).map Fin.succ)
  rw [List.map_map] at h
  exact ⟨_,h,rfl⟩

end Order

/-! ## Support of the exterior image in the signed inducing order -/

namespace Space

def Supported (L : Space n) (I : Indices d n) {m : ℕ} (x : (L.power m).V) :=
  ∀ J : Indices m n, L.entry J x ≠ 0 → ∀ k, J k ∈ Set.range I

theorem Supported.card {m : ℕ} {x : (L.power m).V} (hs : L.Signed (d := m) (-1) x)
    (h : L.Supported I (m := m) x) (hn : x ≠ 0) : m ≤ d := by
  have hne : ∃ J : Indices m n, L.entry J x ≠ 0 := by
    by_contra! e
    exact hn (L.entries_ext fun j ↦ by rw [e,map_zero])
  obtain ⟨J,hJ⟩ := hne
  have hj : Function.Injective J := by by_contra he; exact hJ (hs.repeated he)
  choose f hf using h J hJ
  have hf' : Function.Injective f := by
    intro i j e
    apply hj
    rw [← hf i,← hf j,e]
  simpa using Fintype.card_le_of_injective f hf'

theorem Supported.of_head {x : (L.power (d+1)).V} {m : ℕ} {I : Indices m n}
    (hs : L.Signed (d := d+1) (-1) x)
    (hh : ∀ i, i ∉ Set.range I → (L.power d).component i x = 0) :
    L.Supported (m := d+1) I x := by
  intro J hj k
  by_contra he
  have h : L.entry (J ∘ swap 0 k) x = 0 := by
    rw [L.entry_next,Function.comp_apply,swap_apply_left,hh _ he,map_zero]
  rw [← entry_shuffle,hs.permuted,map_smul] at h
  rcases parity_cases (swap 0 k) with hp|hp <;> simp [hp,hj] at h

end Space

namespace Order

namespace Shift
variable {m : ℕ} (S : Shift A B a d) (ha : A.Presents D) (hl : L.Rational)
    (hp : Opposition.positive D) (ht : Opposition.polynomial D a)
include S ha hl hp ht

theorem support {x : (L.power m).V}
    (hx : A.Generated (L.power m) x) (hs : L.Signed (d := m) (-1) x) :
    L.Supported (m := m) S.I (S.X.f (L.power m) (A.fused L a (-1) m x)) := by
  cases m with
  | zero => intro _ _ i; exact Fin.elim0 i
  | succ m =>
    apply Supported.of_head (S.X.signed hl (fused_symmetry ha hl hp ht (.inr rfl) hx.weight hs))
    intro i hi
    obtain ⟨w,hw,he⟩ := hx.first hl a (-1)
    have hu := hl.power m
    have hk := S.X.generated_highest S.old S.successive (S.ordered ha) hw
    have hz := highest_up hu S.successive
      (u := S.u) (v := S.v) (by rw [S.old.sum]; exact S.X.weight hu.defining _ hw.weight) hk a
    rw [he,S.X.polynomial hu w hw.weight,oriented,Module.End.mul_apply]
    erw [block_scalar S.successive hz ((S.initial i).mpr hi),Complex.ofReal_intCast,sub_self,zero_smul]

theorem vanishing {x : (L.power m).V} (h : d < m)
    (hx : A.Generated (L.power m) x) (hs : L.Signed (d := m) (-1) x) :
    A.H (L.power m) (A.fused L a (-1) m x) = 0 := by
  apply S.X.radical ha (hl.power m) (hx.fused hl _ _).weight
  by_contra hn
  exact h.not_ge ((S.support ha hl hp ht hx hs).card
    (S.X.signed hl (fused_symmetry ha hl hp ht (.inr rfl) hx.weight hs)) hn)

end Shift

/-! ## Passing from the generated tensors to all alternating tensors -/

theorem alternating_lift (ha : A.Presents D) (hl : L.Rational)
    (hx : x ∈ (L.power d).weight A.γ) (hs : L.Signed (d := d) (-1) x) :
    ∃ y, A.Generated (L.power d) y ∧ L.Signed (d := d) (-1) y ∧
      A.H (L.power d) y = A.H (L.power d) x := by
  obtain ⟨w,hw,he⟩ := generated_image ha (hl.power d) hx
  let c := (Fintype.card (Perm (Fin d)):ℂ)
  have hc : c ≠ 0 := by unfold c; exact_mod_cast Fintype.card_ne_zero
  let f := fun σ : Perm (Fin d) ↦ parity σ • L.shuffle σ w
  have hg : A.Generated (L.power d) (∑ σ, f σ) :=
    (A.generated _).sum_mem fun σ _ ↦ Generated.smul _ (hw.shuffle hl σ)
  have hy : L.Signed (d := d) (-1) (∑ σ, f σ) := by
    intro i j hij
    rw [map_sum,smul_sum]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft (swap i j)) f)
    apply sum_congr rfl
    intro σ _
    change _ = f (swap i j * σ)
    simp only [f,parity_mul,parity_swap hij,map_smul,L.shuffle_product,
      Complex.ofReal_neg,Complex.ofReal_one,mul_smul]
  refine ⟨_,hg.smul c⁻¹,hy.scale _,?_⟩
  have h (σ : Perm (Fin d)) : A.H (L.power d) (f σ) = A.H (L.power d) x := by
    rw [show f σ = parity σ • L.shuffle σ w from rfl,map_smul,
      opposition_map (hl.power _) (hl.power _) _ (L.shuffle_equiv _),he,
      ← opposition_map (hl.power _) (hl.power _) _ (L.shuffle_equiv _),hs.permuted,map_smul]
    rcases parity_cases σ with h'|h' <;> simp [h']
  rw [map_smul,map_sum]
  simp only [h,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ]
  exact inv_smul_smul₀ hc _

theorem shuffle_radical (hl : L.Rational) (hx : A.H (L.power d) x = 0)
    (σ : Perm (Fin d)) : A.H (L.power d) (L.shuffle σ x) = 0 := by
  rw [opposition_map (hl.power d) (hl.power d) _ (L.shuffle_equiv _),hx,map_zero]

theorem fused_radical (ha : A.Presents D) (hl : L.Rational)
    (hx : x ∈ (L.power d).weight A.γ) (hh : A.H (L.power d) x = 0) (z ε : ℝ) :
    A.H (L.power d) (A.fused L z ε d x) = 0 := by
  cases d with
  | zero => exact hh
  | succ d =>
    rw [fused,List.ofFn_eq_map]
    generalize List.finRange (d+1) = l
    suffices ∀ l : List (Fin (d+1)), ∀ y ∈ (L.power (d+1)).weight A.γ,
        A.H (L.power (d+1)) y = 0 → A.H (L.power (d+1))
          ((l.map fun i ↦ A.position L i (z+ε*i.val)).prod y) = 0 from this l x hx hh
    intro r
    induction r using List.reverseRecOn with
    | nil => exact fun _ _ h ↦ h
    | append_singleton l i ih =>
      intro y hy h
      rw [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,Module.End.mul_apply]
      apply ih _ (A.position_weight hl _ _ hy)
      rw [position,Module.End.mul_apply,Module.End.mul_apply]
      exact shuffle_radical hl (polynomial_radical ha (hl.power d)
        (L.shuffle_weight _ hy) (shuffle_radical hl h _) _) _

theorem Shift.above (S : Shift A B a d) (ha : A.Presents D) (hl : L.Rational)
    (hp : Opposition.positive D) (ht : Opposition.polynomial D a)
    {m : ℕ} {x : (L.power m).V} (h : d < m)
    (hx : x ∈ (L.power m).weight A.γ) (hs : L.Signed (d := m) (-1) x) :
    A.H (L.power m) (A.fused L a (-1) m x) = 0 := by
  obtain ⟨y,hy,hys,he⟩ := alternating_lift ha hl hx hs
  have hh := fused_radical ha hl (Submodule.sub_mem _ hx hy.weight)
    (by rw [map_sub,he,sub_self]) a (-1)
  rwa [map_sub,map_sub,S.vanishing ha hl hp ht h hy hys,sub_zero] at hh

end Order

end Upq.Angular

end
