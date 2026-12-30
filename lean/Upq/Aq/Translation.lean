import Upq.Aq.EulerFormula

/-! # The residual compact weight and its extension by zeros -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
namespace Upq.Aq.Pf
open Angular
open scoped Classical
variable {p q n h : ℕ} {G : UnitaryPair p q} {X Y : Representations.{0} G.pair}
  {I J U V : Columns} {w c : Column} {D S T : Rows} {A : Order q} {s : Table q}
  {t a b k r z : ℤ} {f g : ℤ → ℤ} {α β : Type} {L E : Multiset ℤ}

def residualEntry (w : Column) (f : ℤ → ℤ) (i : Fin w.r) :=
  f (line w.high i) - line w.high i
def residual (w : Column) (f : ℤ → ℤ) := enum (residualEntry w f)
def tested (w : Column) (q : ℕ) (f : ℤ → ℤ) := residual w f + Multiset.replicate q 0

def ShiftedTarget [Fintype α] (p : ℕ) (L : Multiset ℤ) (b : α → ℤ) : Prop :=
  ∃ (u : α → ℤ) (e : α ≃ Fin p), enum u = L ∧
    (∀ i j, e i ≤ e j → u j ≤ u i) ∧ ∀ i, b i = u i + p - 1 - (e i).val

theorem residual_sorted (w : Column) (hf : Inflation f) :
    Antitone (residualEntry w f) :=
  fun _ _ hij ↦ hf.gaps ((line_anti _).antitone hij)

theorem residual_pos (w : Column) (hf : Inflation f) (i : Fin w.r) :
    0 ≤ residualEntry w f i := sub_nonneg.mpr (hf.above _)

theorem tested_shifted (hp : q + w.r = p) (hf : Inflation f) :
    ShiftedTarget p (tested w q f) (upperTest p w f (q := q)) := by
  let e : Index q w.r ≃ Fin p :=
    ((sumComm _ _).trans finSumFinEquiv).trans (finCongr ((Nat.add_comm _ _).trans hp))
  have e₁ (i : Fin q) : (e (.inl i)).val = w.r+i.val := rfl
  have e₂ (j : Fin w.r) : (e (.inr j)).val = j.val := rfl
  refine ⟨Sum.elim (fun _ : Fin q ↦ (0:ℤ)) (residualEntry w f),e,?_,?_,?_⟩
  · rw [enum_sum,tested,add_comm]
    change residual w f + enum (fun _ : Fin q ↦ (0:ℤ)) = _
    rw [enum,Multiset.map_const',card_val,card_univ,Fintype.card_fin]
  · rintro (i|i) (j|j) he
    · exact le_rfl
    · change (e (.inl i)).val ≤ (e (.inr j)).val at he
      rw [e₁,e₂] at he
      omega
    · exact residual_pos w hf i
    · exact residual_sorted w hf (show i ≤ j from he)
  rintro (i|i)
  · rw [upperTest,Laurent.index,Sum.elim_inl,Sum.elim_inl,e₁]
    omega
  rw [upperTest,Laurent.index,Sum.elim_inr,Sum.elim_inr,e₂,distanceList,
    distance,residualEntry,line]
  omega

theorem tested_total (w : Column) (q : ℕ) (f : ℤ → ℤ) :
    (tested w q f).sum = (residual w f).sum := by simp [tested,Multiset.sum_replicate]

theorem tested_pos (w : Column) (q : ℕ) (hf : Inflation f) :
    ∀ z ∈ tested w q f, 0 ≤ z := by
  intro z hz
  rcases Multiset.mem_add.mp hz with hm|hm
  · obtain ⟨i,rfl⟩ := mem_enum.mp hm
    exact residual_pos w hf _
  exact (Multiset.mem_replicate.mp hm).2.ge

@[simp] theorem tested_card (w : Column) (q : ℕ) (f : ℤ → ℤ) :
    (tested w q f).card = q+w.r := by simp [tested,residual,add_comm]

theorem tested_id (hp : q+w.r = p) : tested w q id = Multiset.replicate p 0 := by
  have he : residualEntry w id = fun _ ↦ 0 := by funext i; simp [residualEntry]
  rw [tested,residual,he,enum,Multiset.map_const',card_val,card_univ,Fintype.card_fin,
    add_comm,← Multiset.replicate_add,hp]

section
/-! ## Exterior powers and projection to a generalized infinitesimal character -/

def coords (k : ℤ) (f : ℤ → ℤ) (x : α → ℤ) : α → ℤ := fun i ↦ f (x i) + k
def picked (t : ℤ) (x : ℤ) := decide (t ≤ x)
def raiseBy (u : α → ℤ) (b : α → Bool) (i : α) : ℤ := u i + (b i).toNat
def selected (u : α → ℤ) (t : ℤ) (i : α) : Bool := picked t (u i)

theorem farther (t y : ℤ) (b : Bool) (h : b ≠ picked t y) :
    (y + b.toNat - t)^2 < (y + (picked t y).toNat - t)^2 := by
  by_cases he : t ≤ y
  · simp [picked,he] at h
    rw [h]
    simp only [picked,decide_eq_true he,Bool.toNat_false,Bool.toNat_true]
    push_cast
    nlinarith
  simp [picked,he] at h
  rw [h]
  simp only [picked,decide_eq_false he,Bool.toNat_false,Bool.toNat_true]
  push_cast
  nlinarith [show y+1 ≤ t by omega]

/-- The comparison with a shifted square is strict at every coordinate at
which the selected subset changes. No assumption on multiplicities is needed. -/
theorem unique_selection [Fintype α] {u : α → ℤ} {b : α → Bool}
    (he : enum (raiseBy u b) = enum (raiseBy u (selected u t))) :
    b = selected u t := by
  let T (d : α → Bool) (i : α) := (raiseBy u d i - t)^2
  have hlt (i) (hi : b i ≠ selected u t i) :
      T b i < T (selected u t) i := farther _ _ _ hi
  have hle (i) (_ : i ∈ univ) : T b i ≤ T (selected u t) i := by
    by_cases hi : b i = selected u t i
    · simp only [T,raiseBy,hi,le_refl]
    exact (hlt i hi).le
  have hs : ∑ i, T b i = ∑ i, T (selected u t) i := by
    have hm := congrArg (fun R : Multiset ℤ ↦ (R.map fun z ↦ (z - t)^2).sum) he
    simp only [enum,Multiset.map_map] at hm
    exact hm
  funext i
  exact by_contra fun hi ↦ (hlt i hi).ne ((sum_eq_sum_iff_of_le hle).mp hs i (mem_univ i))

def exteriorDegree (L : Multiset ℤ) (k t : ℤ) (f : ℤ → ℤ) : ℕ :=
  (L.map fun x ↦ (picked t (f x + k)).toNat).sum

def liftIC (L : Multiset ℤ) (k : ℤ) (g : ℤ → ℤ) := L.map (fun x ↦ g x + k)

def OneStep (L : Multiset ℤ) (k t : ℤ) (f g : ℤ → ℤ) : Prop :=
  ∀ z ∈ L, g z = f z + (picked t (f z + k)).toNat

variable {B : Type 1} [AddCommGroup B]
  {π : ℕ → Multiset ℤ → B → B} {C : (ℤ → ℤ) → B}

/-- The exterior tensor identity, in the Grothendieck group. A summand
indexed by a subset occurs once, with value zero for a non-dominant
ordinary Levi weight. The formula applies to any labelling of the slots. -/
def TensorLaw (π : ℕ → Multiset ℤ → B → B) (L : Multiset ℤ) (k : ℤ)
    (C : (ℤ → ℤ) → B) : Prop :=
  ∀ (x : Fin L.card → ℤ), enum x = L →
    ∃ V : (Fin L.card → ℤ) → B, (∀ g, Inflation g → V (coords k g x) = C g) ∧
      ∀ f, Inflation f → ∀ (m : ℕ) (E : Multiset ℤ),
        π m E (C f) = ∑ d : Fin L.card → Bool,
          if (∑ i, (d i).toNat) = m ∧ enum (raiseBy (coords k f x) d) = E
            then V (raiseBy (coords k f x) d) else 0

theorem TensorLaw.step (H : TensorLaw π L k C) (hf : Inflation f) (hg : Inflation g)
    (h : OneStep L k t f g) :
    π (exteriorDegree L k t f) (liftIC L k g) (C f) = C g := by
  obtain ⟨x,hx⟩ := enumerate (α := Fin L.card) L (Fintype.card_fin _).symm
  obtain ⟨V,hV,hπ⟩ := H x hx
  let u := coords k f x
  let d := selected u t
  have hu : raiseBy u d = coords k g x := by
    funext i
    have hi : x i ∈ L := hx ▸ (mem_enum.mpr ⟨i,rfl⟩ : x i ∈ enum x)
    simp only [raiseBy,d,selected,u,coords,h (x i) hi]
    omega
  have he : enum (raiseBy u d) = liftIC L k g := by
    rw [hu]
    exact (enum_map (fun y ↦ g y + k) x).symm.trans (congrArg (fun R ↦ liftIC R k g) hx)
  have hm : ∑ i, (d i).toNat = exteriorDegree L k t f := by
    refine Eq.trans ?_ (congrArg (fun R ↦ exteriorDegree R k t f) hx)
    rw [exteriorDegree,enum_map]
    rfl
  rw [hπ f hf,Finset.sum_eq_single_of_mem d (mem_univ _)]
  · rw [if_pos ⟨hm,he⟩,hu,hV g hg]
  intro b _ hb
  apply if_neg
  exact fun h' ↦ hb (unique_selection (h'.2.trans he.symm))
end

section
/-! ## Translation on a finite set of infinitesimal characters -/

def partialLift (f : ℤ → ℤ) (n : ℕ) (z : ℤ) := z + min (n:ℤ) (f z - z)

theorem Inflation.partialLift (hf : Inflation f) (n : ℕ) :
    Inflation (partialLift f n) := by
  constructor
  · intro x y h
    exact add_lt_add_of_lt_of_le h (min_le_min le_rfl (hf.gaps h.le))
  intro z
  have := hf.above z
  unfold Pf.partialLift
  omega

theorem zero_lift (hf : Inflation f) : partialLift f 0 = id := by
  funext z
  have := hf.above z
  simp [partialLift, min_eq_left (show (0:ℤ) ≤ f z - z by omega)]

theorem step_of_same (L : Multiset ℤ) (k : ℤ) (h : ∀ x ∈ L, f x = g x) :
    ∃ t, OneStep L k t f g := by
  obtain ⟨b,hb⟩ := (L.finite_toSet.image f).bddAbove
  refine ⟨b+k+1,fun z hz ↦ ?_⟩
  have he : f z ≤ b := hb ⟨z,hz,rfl⟩
  rw [picked,decide_eq_false (show ¬ b+k+1 ≤ f z+k by omega),← h z hz]
  simp

theorem next_lift (L : Multiset ℤ) (k : ℤ) (hf : Inflation f) (n : ℕ) :
    ∃ t, OneStep L k t (partialLift f n) (partialLift f (n+1)) := by
  let R := L.toFinset.filter fun z ↦ (n:ℤ) < f z - z
  by_cases hn : R.Nonempty
  · obtain ⟨z,hz,hl⟩ := R.exists_min_image id hn
    have hz' := (mem_filter.mp hz).2
    refine ⟨partialLift f n z + k,fun y hy ↦ ?_⟩
    by_cases hey : n < f y - y
    · have hzy : z ≤ y := hl y (mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hy,hey⟩)
      have h := add_le_add_left ((hf.partialLift n).strict.monotone hzy) k
      rw [picked,decide_eq_true h,Bool.toNat_true]
      unfold partialLift
      omega
    have hyz : y < z := lt_of_not_ge fun h ↦ hey (hz'.trans_le (hf.gaps h))
    have h := add_lt_add_left ((hf.partialLift n).strict hyz) k
    rw [picked,decide_eq_false h.not_ge,Bool.toNat_false]
    unfold partialLift
    omega
  apply step_of_same
  intro x hx
  have he : ¬(n:ℤ) < f x - x :=
    fun hy ↦ hn ⟨_,mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hx,hy⟩⟩
  unfold partialLift
  omega

/-- Every prescribed increasing displacement on finitely many integral
coordinates is a composite of simultaneous upper interval increments. -/
theorem inflate_induction (L : Multiset ℤ) (k : ℤ) (P : (ℤ → ℤ) → Prop) (h₀ : P id)
    (hs : ∀ f g t, Inflation f → Inflation g → OneStep L k t f g → P f → P g)
    (hf : Inflation f) : P f := by
  have hi (n : ℕ) : P (partialLift f n) := by
    induction n with
    | zero => exact (zero_lift hf).symm ▸ h₀
    | succ n ih =>
      obtain ⟨t,h⟩ := next_lift L k hf n
      exact hs _ _ t (hf.partialLift n) (hf.partialLift _) h ih
  obtain ⟨N,hN⟩ := (L.finite_toSet.image (fun x ↦ f x-x)).bddAbove
  have he (z) (hz : z ∈ L) : partialLift f N.toNat z = f z := by
    have : f z-z ≤ N := hN ⟨z,hz,rfl⟩
    unfold partialLift
    omega
  obtain ⟨t,ht⟩ := step_of_same L k he
  exact hs _ _ t (hf.partialLift _) hf ht (hi _)

variable {B : Type 1} [AddCommGroup B]
  {π : ℕ → Multiset ℤ → B → B} {C R : (ℤ → ℤ) → B}

/-- The same projection is used on both sides of a comparison. -/
theorem TensorLaw.preserve (hc : TensorLaw π L k C) (hr : TensorLaw π L k R)
    (P : B → B → Prop) (h : P (C id) (R id))
    (hπ : ∀ m E u v, P u v → P (π m E u) (π m E v)) (hf : Inflation f) :
    P (C f) (R f) := by
  refine inflate_induction L k (fun g ↦ P (C g) (R g)) h ?_ hf
  intro f g t h₁ h₂ hs h₀
  rw [← hc.step h₁ h₂ hs,← hr.step h₁ h₂ hs]
  exact hπ _ _ _ _ h₀

theorem TensorLaw.zero (hc : TensorLaw π L k C) (h : C id = 0)
    (hπ : ∀ m E, π m E 0 = 0) (hf : Inflation f) : C f = 0 := by
  refine hc.preserve hc (fun u _ ↦ u = 0) h ?_ hf
  rintro m E _ v rfl
  exact hπ _ _
end

end Upq.Aq.Pf

end
