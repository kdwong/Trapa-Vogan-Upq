import Upq.VolumeSign

/-! # Alternating tensors of full degree are determined by one entry -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {m n d : ℕ} {L : Space n} {x : (L.power d).V}

theorem Signed.negated (hs : L.Signed (d := d) (-1) x) {i j : Fin d} (h : i ≠ j) :
    L.shuffle (swap i j) x = -x := by
  simpa [neg_eq_iff_eq_neg] using hs i j h

theorem Signed.permuted (hs : L.Signed (d := d) (-1) x) (σ : Perm (Fin d)) :
    L.shuffle σ x = parity σ • x := by
  induction σ using Perm.swap_induction_on with
  | one => simp
  | swap_mul τ i j h ih =>
    rw [← shuffle_product,ih,map_smul,hs.negated h,parity_mul,parity_swap h,
      mul_smul,neg_one_smul,smul_neg]

theorem Signed.repeated (hs : L.Signed (d := d) (-1) x) {a : Indices d n}
    (h : ¬Function.Injective a) : L.entry a x = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,he,hij⟩ := h
  have e : a ∘ swap i j = a := by
    funext k
    simp only [Function.comp_apply,swap_apply_def]
    split
    · subst k; exact he.symm
    · split
      · subst k; exact he
      · rfl
  have ht := L.entry_shuffle (swap i j) x a
  rw [e,hs.negated hij,map_neg] at ht
  have hh : (2:ℂ) • L.entry a x = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero]; exact ht
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

theorem Signed.top_entry {x : (L.power n).V} (hs : L.Signed (d := n) (-1) x) (a : Indices n n) :
    L.entry a x = volume a • L.entry _root_.id x := by
  by_cases h : Function.Injective a
  · let σ := Equiv.ofBijective a (Finite.injective_iff_bijective.mp h)
    change L.entry (_root_.id ∘ σ) x = volume (n := n) σ • _
    rw [← entry_shuffle,hs.permuted,map_smul,volume_perm]
  · rw [hs.repeated h,volume_zero h,zero_smul]

theorem Signed.top_ext {x y : (L.power n).V} (hx : L.Signed (d := n) (-1) x)
    (hy : L.Signed (d := n) (-1) y) (σ : Perm (Fin n))
    (h : L.entry σ x = L.entry σ y) : x = y := by
  rw [hx.top_entry,hy.top_entry,volume_perm] at h
  have he : L.entry _root_.id x = L.entry _root_.id y := by
    rcases parity_cases σ with h₁|h₁ <;> simpa [h₁] using h
  apply L.entries_ext
  intro a
  rw [hx.top_entry,hy.top_entry,he]

theorem Signed.scale (hx : L.Signed (d := d) (-1) x) (c : ℂ) :
    L.Signed (d := d) (-1) (c • x) := by
  intro i j hij
  rw [map_smul,smul_comm,hx i j hij]

end Upq.Angular.Space
