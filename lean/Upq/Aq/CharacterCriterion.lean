import Upq.Aq.Triangularity

/-! # Separating unordered pair sums on a finite interval -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
namespace Upq.Aq.Pf
open Angular
open scoped Classical
variable {p q n h : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {I J U V : Columns} {w c : Column} {D S T : Rows} {A : Order q} {s : Table q}
  {t a b k r z : ℤ} {f g : ℤ → ℤ} {α β : Type} {L E : Multiset ℤ}
variable {K : Multiset ℤ → Multiset ℤ → ℂ}

def offset (a x : ℤ) : ℤ := x + 3^(x-a).toNat

theorem offset_inflation (a : ℤ) : Inflation (offset a) := by
  constructor
  · intro x y h
    have ht : (3:ℤ)^(x-a).toNat ≤ 3^(y-a).toNat :=
      pow_le_pow_right₀ (by decide) (Int.toNat_le_toNat (by omega))
    unfold offset; omega
  intro x
  unfold offset
  exact le_add_of_nonneg_right (by positivity)

theorem gap_offset (l x : ℤ) : 2 * offset l x < offset l (x+1) + offset l l := by
  have hp (n : ℕ) : (n:ℤ) ≤ 3^n := by
    exact_mod_cast (show n < (3:ℕ)^n from Nat.lt_pow_self (by decide)).le
  unfold offset
  by_cases h : l ≤ x
  · rw [show (x+1-l).toNat = (x-l).toNat+1 by omega,pow_succ,sub_self,Int.toNat_zero,pow_zero]
    have := hp (x-l).toNat
    omega
  rw [Int.toNat_eq_zero.mpr (show x-l ≤ 0 by omega),
    Int.toNat_eq_zero.mpr (show x+1-l ≤ 0 by omega),sub_self,Int.toNat_zero,pow_zero]
  omega

def InRange (w : Column) (x : Angular.Row) := w.low ≤ x.v ∧ x.u ≤ w.high

theorem in_range (hw : Encloses w I) (he : entries I = endpoints D) {x} (hx : x ∈ D) :
    InRange w x := by
  have h (y) (hy : y ∈ endpoints D) := Column.mem_entries.mp (covered hw (he.symm ▸ hy))
  exact ⟨(h x.v (Multiset.mem_add.mpr (.inr (Multiset.mem_map.mpr ⟨_,hx,rfl⟩)))).1,
    (h x.u (Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨_,hx,rfl⟩)))).2⟩

theorem offset_lt {x y : Angular.Row} (hy : InRange w y) (h : x.u < y.u) (r : ℤ) :
    angle r (offset w.low) x < angle r (offset w.low) y := by
  have hm := (offset_inflation w.low).strict.monotone
  have h₁ := hm x.valid
  have h₂ := hm hy.1
  have h₃ := hm (show x.u + 1 ≤ y.u by omega)
  have h₄ := gap_offset w.low x.u
  unfold angle
  omega

theorem offset_inj {x y : Angular.Row} (hx : InRange w x) (hy : InRange w y)
    (he : angle r (offset w.low) x = angle r (offset w.low) y) : x = y := by
  have hu := le_antisymm (le_of_not_gt fun h ↦ (offset_lt hx h r).ne he.symm)
    (le_of_not_gt fun h ↦ (offset_lt hy h r).ne he)
  apply Angular.Row.ext hu
  unfold angle at he
  rw [hu] at he
  exact (offset_inflation w.low).strict.injective (by omega)

theorem map_inj {D S : Multiset α} {P : α → Prop} {g : α → β}
    (h : ∀ x y, P x → P y → g x = g y → x = y)
    (hd : ∀ x ∈ D, P x) (hs : ∀ x ∈ S, P x) (he : D.map g = S.map g) : D = S := by
  have hi : Function.Injective (fun x : Subtype P ↦ g x.val) :=
    fun x y e ↦ Subtype.ext (h _ _ x.property y.property e)
  have h' : D.pmap (Subtype.mk (p := P)) hd = S.pmap (Subtype.mk (p := P)) hs := by
    apply Multiset.map_injective hi
    simpa only [Multiset.map_pmap,Multiset.pmap_eq_map] using he
  simpa only [Multiset.map_pmap,Multiset.pmap_eq_map,Multiset.map_id'] using
    congrArg (Multiset.map Subtype.val) h'

theorem separating_of_inj (hw : Encloses w I)
    (h : ∀ x y, InRange w x → InRange w y → angle r f x = angle r f y → x = y) :
    Separating I r f := fun _ _ hd hs ↦ map_inj h (fun _ ↦ in_range hw hd) (fun _ ↦ in_range hw hs)

/-! ## Extracting a rectangle count from translated angular weights -/

def height (w : Column) (r : ℤ) :=
  2 * (|offset w.low w.low| + |offset w.low w.high|) + |r|

theorem height_nonneg (w : Column) (r : ℤ) : 0 ≤ height w r := by unfold height; positivity

theorem InRange.height_bound {x : Angular.Row} (hx : InRange w x) (r : ℤ) :
    |angle r (offset w.low) x| ≤ height w r := by
  have hm := (offset_inflation w.low).strict.monotone
  have h₁ := hm hx.1
  have h₂ := hm x.valid
  have h₃ := hm hx.2
  unfold angle height
  rw [abs_le]
  have := neg_le_abs (offset w.low w.low)
  have := le_abs_self (offset w.low w.high)
  have := neg_le_abs r
  have := le_abs_self r
  have := abs_nonneg (offset w.low w.low)
  have := abs_nonneg (offset w.low w.high)
  omega

def levels (a b x : ℤ) := step a x + step b x
def stretch (w : Column) (N a b : ℤ) (x : ℤ) := offset w.low x + N * levels a b x

theorem stretch_inflation (w : Column) {N : ℤ} (hN : 0 ≤ N) (a b : ℤ) :
    Inflation (stretch w N a b) := by
  have hm := offset_inflation w.low
  constructor
  · intro x y h
    apply add_lt_add_of_lt_of_le (hm.strict h)
    apply mul_le_mul_of_nonneg_left _ hN
    unfold levels step; split_ifs <;> omega
  intro x
  exact (hm.above _).trans (le_add_of_nonneg_right
    (mul_nonneg hN (add_nonneg (step_nonneg _ _) (step_nonneg _ _))))

theorem angle_stretch (x : Angular.Row) (w : Column) (r N a b : ℤ) :
    angle r (stretch w N a b) x = angle r (offset w.low) x +
      N * (levels a b x.u + levels a b x.v) := by unfold angle stretch; ring

theorem perturb {N x y m n : ℤ} (h : |x-y| < N) (he : x + N*m = y + N*n) : x = y := by
  have hd : N ∣ x-y := ⟨n-m,by rw [mul_sub]; omega⟩
  exact sub_eq_zero.mp (abs_eq_zero.mp (Int.eq_zero_of_dvd_of_nonneg_of_lt
    (abs_nonneg _) h ((dvd_abs _ _).mpr hd)))

theorem separating_stretch (hw : Encloses w I) {N : ℤ} (hN : 2 * height w r < N) (a b : ℤ) :
    Separating I r (stretch w N a b) := by
  apply separating_of_inj hw
  intro x y hx hy he
  rw [angle_stretch,angle_stretch] at he
  apply offset_inj hx hy (r := r)
  apply perturb _ he
  exact (abs_sub _ _).trans_lt ((add_le_add (hx.height_bound _) (hy.height_bound _)).trans_lt
    (by omega))

theorem step_rect (x y a b : ℤ) :
    max 0 (levels a b x + levels a b y - 2) = step a x * step b y + step a y * step b x := by
  unfold levels step
  split_ifs <;> omega

theorem stretch_bound {x : Angular.Row} (hx : InRange w x) {N : ℤ} (hN : 0 ≤ N)
    (r a b : ℤ) : |max 0 (angle r (stretch w N a b) x - 2*N) -
      N * (step a x.u * step b x.v + step a x.v * step b x.u)| ≤ height w r := by
  rw [← step_rect,angle_stretch,mul_max_of_nonneg _ _ hN,mul_zero,mul_sub,mul_comm N 2]
  have := abs_le.mp (hx.height_bound r)
  rw [abs_le]
  omega

theorem tail_estimate (hw : Encloses w I) (he : entries I = endpoints D)
    {N : ℤ} (hN : 0 ≤ N) (r a b : ℤ) :
    |tail (sums r (stretch w N a b) D) (2*N) - N * rect D a b| ≤ D.card * height w r := by
  have hr (x) (hx : x ∈ D) := in_range hw he hx
  clear he
  induction D using Multiset.induction_on with
  | empty => simp
  | @cons x D ih =>
    rw [Multiset.forall_mem_cons] at hr
    have h₁ := stretch_bound hr.1 hN r a b
    have h₂ := ih hr.2
    rw [sums_cons,tail_cons,rect_cons,mul_add,Multiset.card_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,abs_le]
    rw [abs_le] at h₁ h₂
    omega

/-! ## Identification from translated compact multiplicities -/

theorem by_stretch (hw : Encloses w I) (he : entries I = endpoints D)
    (hs : entries I = endpoints S) (r : ℤ)
    (hd : ∀ f, Inflation f → Separating I r f →
      ∀ z, tail (sums r f D) z ≤ tail (sums r f S) z) : Precedes D S := by
  intro a b
  let N := 2 * height w r + D.card * height w r + S.card * height w r + 1
  have hh := height_nonneg w r
  have hn : 0 ≤ N := by unfold N; positivity
  have hl : 2 * height w r < N := by
    have : (0:ℤ) ≤ D.card * height w r := by positivity
    have : (0:ℤ) ≤ S.card * height w r := by positivity
    unfold N; omega
  have h := hd _ (stretch_inflation w hn a b) (separating_stretch hw hl a b) (2*N)
  have h₁ := abs_le.mp (tail_estimate hw he hn r a b)
  have h₂ := abs_le.mp (tail_estimate hw hs hn r a b)
  by_contra! ha
  have h₃ : N * (rect S a b + 1) ≤ N * rect D a b :=
    mul_le_mul_of_nonneg_left (by omega) hn
  rw [mul_add,mul_one] at h₃
  omega

/-- The consequences of the translated Euler formula and exactness
used in the identification. The first implication includes zero
cohomological inductions. The second uses an actual simple quotient. -/
structure CompactTests (K : Multiset ℤ → Multiset ℤ → ℂ)
    (G : UnitaryPair p q) (I : Columns) (w : Column) (k : ℤ)
    (X : Representations.{0} G.pair) (s : Table q) : Prop where
  triangular : Triangular K q
  detects : ∀ (f : ℤ → ℤ) (L : Multiset ℤ), Inflation f → L.card = q →
    Character K (originAt p q k) f I s L ≠ 0 → Nontrivial X.V
  lower : ∀ D (A : Order q), A.Presents D → LargeFlag G X A (originAt p q k) →
    Character K (originAt p q k) id I s (sums (originAt p q k) id D) ≠ 0 ∧
    ∀ (f : ℤ → ℤ) (L : Multiset ℤ), Inflation f → L.card = q → Character K (originAt p q k) f I s L ≠ 0 →
      ∀ z, tail (sums (originAt p q k) f D) z ≤ tail L z

def TestFormula : Prop :=
  ∀ {p q} {G : UnitaryPair p q} {I : Columns} {w : Column} {k : ℤ}
    {X : Representations.{0} G.pair}, Square q I → Cover p q I w k → Induced G I w k X →
    ∃ (s : Table q) (K : Multiset ℤ → Multiset ℤ → ℂ), Layout I s ∧ CompactTests K G I w k X s

theorem TestFormula.live (A : TestFormula) (hi : Square q I) (hw : Cover p q I w k)
    (hx : Induced G I w k X) (hd : Support I D) : Nontrivial X.V := by
  obtain ⟨s,K,hs,hK⟩ := A hi hw hx
  have hf : Separating I (originAt p q k) (offset w.low) :=
    separating_of_inj hw.contains fun _ _ ↦ offset_inj
  obtain ⟨L,hl,hn,_⟩ := nonzero_min hK.triangular hi.sig hs hd hf 0
  exact hK.detects _ L (offset_inflation _) hl hn

theorem TestFormula.least (H : TestFormula) (hi : Square q I) (hw : Cover p q I w k)
    (hx : Induced G I w k X) (hq : D.card = q) (he : entries I = endpoints D)
    (ha : A.Presents D) (F : LargeFlag G X A (originAt p q k)) : Least I D := by
  obtain ⟨s,K,hs,hK⟩ := H hi hw hx
  obtain ⟨hid,hf⟩ := hK.lower D A ha F
  have hle (S) (hS : Support I S) : Precedes D S := by
    apply by_stretch hw.contains he hS.ends (originAt p q k)
    intro f ht hsep z
    obtain ⟨L,hl,hn,hz⟩ := nonzero_min hK.triangular hi.sig hs hS hsep z
    exact (hf f L ht hl hn z).trans hz
  obtain ⟨T,hT,ht⟩ := energy_witness hK.triangular hi.sig hs hq hid
  have hD := by_energy (he.symm.trans hT.ends) (hle T hT) ht
  exact ⟨hD.symm ▸ hT,hle⟩

theorem TestFormula.identify (H : TestFormula) (G : UnitaryPair p q) (hi : Square q I)
    (hw : Cover p q I w k) (hd : Support I D) :
    ∃ S, Least I S ∧ Produces G (I ++ [w]) S k := by
  obtain ⟨X,hx⟩ := Aq.induction_exists G ((hw.signature hi.sig).shift k)
  have hn := H.live hi hw hx hd
  obtain ⟨S,hq,he,hr,hf⟩ := real_label hi hw hx hn
  obtain ⟨B,hb⟩ := order_of_card hq
  obtain ⟨F⟩ := hf B hb
  exact ⟨S,H.least hi hw hx hq he hb F,X,hx,hr⟩

theorem TestFormula.criterion (H : TestFormula) : Criterion := by
  constructor
  · intro p q D I w k G hq hi he hw
    constructor
    · intro h
      obtain ⟨B,hb⟩ := order_of_card hq
      obtain ⟨Y,hy,⟨F⟩⟩ := prescribed hi hw he h hb
      exact H.least hi hw hy hq he hb F
    intro hd
    obtain ⟨S,hS,hp⟩ := H.identify G hi hw hd.supp
    rwa [hd.unique hS]
  intro D I ha hd
  obtain ⟨R⟩ := Wings.exists_for 0 D.card 0 I
  obtain ⟨G⟩ := Upq.External.standardPair (0+2*R.m) D.card
  obtain ⟨S,hS,_⟩ := H.identify G ⟨hd.sig,ha⟩ R.cover hd
  exact ⟨S,hS⟩

end Upq.Aq.Pf

end
