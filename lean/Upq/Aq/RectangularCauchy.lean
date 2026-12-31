import Upq.Aq.LeadingMinor

/-! # The compact Cauchy formula for a rectangular polynomial algebra -/

noncomputable section
open Matrix Finset
open scoped Classical
namespace Upq.Aq.Rectangular
open Two
variable {m n k : ℕ}

private def removeColumn (t : Part m n) : Part m n where
  f i := max (t.f i - 1) 0
  nonneg _ := le_max_right _ _
  dec _ _ h := max_le_max (sub_le_sub_right (t.dec h) _) le_rfl
  pad i hi := by rw [t.pad i hi]; decide

private theorem remove_weight (t : Part m n) {d : ℕ} (hd : ∀ i, i < d ↔ 0 < t.f i)
    (L : Mat k k) :
    diagonalWeight t.f L = diagonalPrefix d L * diagonalWeight (removeColumn t).f L := by
  rw [diagonalPrefix,diagonalWeight,diagonalWeight,← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  simp only [hd,removeColumn]
  split
  · rw [show (t.f i).toNat = (max (t.f i - 1) 0).toNat + 1 by omega,pow_succ']
  · simp [show (t.f i).toNat = 0 by omega,show (max (t.f i - 1) 0).toNat = 0 by omega]

/-- A product of leading minors indexed by the columns of the partition. -/
theorem highest_exists (t : Part m n) :
    ∃ f : highest m n t.f t.f, atUnit m n t.f t.f f = 1 := by
  by_cases h : t.f 0 = 0
  · have he (i : ℕ) : t.f i = 0 := le_antisymm ((t.dec (Nat.zero_le i)).trans_eq h) (t.nonneg i)
    refine ⟨⟨1,?_⟩,map_one (ev (unit m n))⟩
    intro L hL R hR X
    simp [diagonalWeight,he]
  have ex : ∃ i, t.f i = 0 := ⟨m,t.pad m (.inl le_rfl)⟩
  let d := Nat.find ex
  have hm : d ≤ m := Nat.find_min' ex (t.pad m (.inl le_rfl))
  have hn : d ≤ n := Nat.find_min' ex (t.pad n (.inr le_rfl))
  have hd (i : ℕ) : i < d ↔ 0 < t.f i := by
    constructor
    · exact fun hi ↦ lt_of_le_of_ne (t.nonneg i) (Ne.symm (Nat.find_min ex hi))
    exact fun hi ↦ lt_of_not_ge fun h' ↦ (not_le.mpr hi) ((t.dec h').trans_eq (Nat.find_spec ex))
  obtain ⟨f,hf⟩ := highest_exists (removeColumn t)
  refine ⟨⟨minor hm hn * f.val,?_⟩,?_⟩
  · intro L hL R hR X
    rw [map_mul,map_mul,minor_transform hm hn hL hR,f.property L hL R hR,
      remove_weight t hd L,remove_weight t hd R]
    ring
  change ev _ _ = 1
  rw [map_mul,unit_minor,one_mul]
  exact hf
termination_by (t.f 0).toNat
decreasing_by
  have := t.nonneg 0
  simp only [removeColumn]
  omega

/-- Multiplicity of a pair of polynomial highest weights in the
symmetric algebra of a matrix space. -/
def multiplicity (u : Part m m) (v : Part n n) :=
  Module.finrank ℂ (highest m n u.f v.f)

theorem cauchy (u : Part m m) (v : Part n n) :
    multiplicity u v = if u.f = v.f then 1 else 0 := by
  split
  next h =>
    let t : Part m n := ⟨u.f,u.nonneg,u.dec,fun i hi ↦ hi.elim
      (fun h ↦ u.pad i (.inl h)) (fun h' ↦ h ▸ v.pad i (.inl h'))⟩
    unfold multiplicity
    rw [← h]
    obtain ⟨f,hf⟩ := highest_exists t
    have hs : Function.Surjective (atUnit m n t.f t.f) := by
      intro c
      exact ⟨c • f,by rw [map_smul,hf,smul_eq_mul,mul_one]⟩
    exact (LinearEquiv.ofBijective _ ⟨atUnit_injective m n t.f t.f,hs⟩).finrank_eq.trans
      (Module.finrank_self ℂ)
  next h =>
    have hz (f : highest m n u.f v.f) : f = 0 := by
      by_contra hn
      exact h (matching u v f hn)
    let : Subsingleton (highest m n u.f v.f) := ⟨fun x y ↦ (hz x).trans (hz y).symm⟩
    exact Module.finrank_eq_zero_of_subsingleton ℂ _

section
variable {ι : Type} [Fintype ι] (a b : ι → ℕ)

abbrev Profiles := ∀ i, Part (a i) (a i) × Part (b i) (b i)

/-- Apply a compact multiplicity functional after decomposing each
polynomial algebra by its two independent highest weights. -/
def symmetricMultiplicity (F : (ι → Sequence) → (ι → Sequence) → ℕ) : ℕ :=
  ∑ᶠ w : Profiles a b, (∏ i, multiplicity (w i).1 (w i).2) *
    F (fun i ↦ (w i).1.f) (fun i ↦ (w i).2.f)

private def double (t : ∀ i, Part (a i) (b i)) : Profiles a b :=
  fun i ↦ (⟨(t i).f,(t i).nonneg,(t i).dec, fun l h ↦ (t i).pad l (.inl (or_self_iff.mp h))⟩,
    ⟨(t i).f,(t i).nonneg,(t i).dec, fun l h ↦ (t i).pad l (.inr (or_self_iff.mp h))⟩)

theorem cauchy_product (F : (ι → Sequence) → (ι → Sequence) → ℕ) :
    symmetricMultiplicity a b F =
      ∑ᶠ t : ∀ i, Part (a i) (b i), F (fun i ↦ (t i).f) (fun i ↦ (t i).f) := by
  have hi : Function.Injective (double a b) := fun s t h ↦ funext fun i ↦
    Two.Part.ext (congrArg (fun x : Part (a i) (a i) × Part (b i) (b i) ↦ x.1.f) (congrFun h i))
  unfold symmetricMultiplicity
  rw [← finsum_emb_domain' hi]
  apply finsum_congr
  intro w
  split
  next h =>
    generalize ht : Classical.choose h = t
    have he := Classical.choose_spec h
    rw [ht] at he
    subst w
    simp [double,cauchy]
  next h =>
    have hn : ∃ i, (w i).1.f ≠ (w i).2.f := by
      by_contra! he
      apply h
      refine ⟨fun i ↦ ⟨(w i).1.f,(w i).1.nonneg,(w i).1.dec,?_⟩,?_⟩
      · intro l hl
        exact hl.elim (fun ha ↦ (w i).1.pad l (.inl ha)) (fun hb ↦
          (congrFun (he i) l).trans ((w i).2.pad l (.inl hb)))
      · exact funext fun i ↦ Prod.ext (Two.Part.ext rfl) (Two.Part.ext (he i))
    obtain ⟨i,hi⟩ := hn
    rw [prod_eq_zero (mem_univ i) (by rw [cauchy,if_neg hi]),zero_mul]
end

end Upq.Aq.Rectangular
end
