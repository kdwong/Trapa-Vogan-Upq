import Upq.Aq.TwoRectangles
import Upq.Aq.MatrixEuler

/-! # Lower multiplicities and the upper invariants -/

noncomputable section
open ClassicalFPP CategoryTheory
open scoped Classical
namespace Upq.Aq
section
open Angular
variable {p q n : ℕ} {G : UnitaryPair p q} {X : Representations.{0} G.pair}
  {c d : Column} {γ : Angular.Weight q}

/-! ## The compact types of a nonzero module and the zero module -/

/-- The zero object belongs to the Serre subcategory of Harish–Chandra modules. -/
theorem hc_of_zero (h : Subsingleton X.V) : X.IsHarishChandra := by
  apply X.isHC_iff.mp
  exact (Langlands.HarishChandra.harishChandra G.algebraic.pair).prop_of_isZero
    ((zero_iff X).mpr h)

theorem Induces.hc {J : Columns} (hx : Induces G J X)
    (hs : Signature J p q) (ha : Admissible J) : X.IsHarishChandra := by
  rcases subsingleton_or_nontrivial X.V with h|h
  · exact hc_of_zero h
  exact (External.mediocre hs ha hx h).1

namespace Two

/-- The unnormalized first determinant has exponent c.low − |d|,
and the two rectangles have sizes c.r × d.s and c.s × d.r. -/
def upperBase (c d : Column) :=
  row (exponent [c,d] ⟨0,by simp⟩ + d.s)
    (exponent [c,d] ⟨1,by simp⟩ - c.s) c.r d.r

def lowerBase (c d : Column) :=
  row (exponent [c,d] ⟨0,by simp⟩ + d.r)
    (exponent [c,d] ⟨1,by simp⟩ - c.r) c.s d.s

theorem bases (t : Term c d) :
    upperBase c d t.k.f t.l.f = t.upper ∧ lowerBase c d t.l.f t.k.f = t.lower := by
  simp only [upperBase,lowerBase,Term.upper,Term.lower,U₁,U₂,V₁,V₂,exponent]
  simp [Column.size,sub_add_eq_sub_sub]
  rw [show c.low - d.r - d.s + d.r = c.low - d.s by omega]

section
/-! ## The two-block compact character before cancellation -/

def At (x : Sequence) (a : Angular.Weight n) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, x i.val - i.val = a (σ i) - (σ i).val

theorem At.id_of_decreasing {x : Sequence} {a : Angular.Weight n} {σ : Equiv.Perm (Fin n)}
    (h : At x a σ) (ha : Antitone a) (hx : Decreases n x) : σ = 1 := by
  have ht : StrictMono σ := by
    intro i j hij
    by_contra! hh
    have := ha hh
    have := hx i.val j.val hij j.isLt
    have := h i
    have := h j
    omega
  exact Equiv.ext fun i ↦ congrFun ht.eq_id i

/-- A fixed upper permutation determines both partitions. -/
theorem at_most_one {t s : Term c d} {a : Angular.Weight (c.r+d.r)}
    {σ : Equiv.Perm (Fin (c.r+d.r))} (ht : At t.upper a σ) (hs : At s.upper a σ) :
    t = s :=
  Term.eq_of_upper fun i h ↦ sub_left_inj.mp ((ht ⟨i,h⟩).trans (hs ⟨i,h⟩).symm)

variable (c d : Column) (x : Angular.Weight p) (y : Angular.Weight q)

def contribution (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) : ℤ :=
  if ∃ t : Term c d, At (upperBase c d t.k.f t.l.f) x σ ∧ At (lowerBase c d t.l.f t.k.f) y τ
  then (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) else 0

theorem contribution_eq (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) :
    contribution c d x y σ τ =
      if ∃ t : Term c d, At t.upper x σ ∧ At t.lower y τ
      then (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) else 0 := by
  have h : (∃ t : Term c d, At (upperBase c d t.k.f t.l.f) x σ ∧
      At (lowerBase c d t.l.f t.k.f) y τ) ↔ ∃ t : Term c d, At t.upper x σ ∧ At t.lower y τ :=
    exists_congr fun t ↦ by rw [(bases t).1,(bases t).2]
  simp only [contribution,h]

def alternation := ∑ σ, ∑ τ, contribution c d x y σ τ

def Signed (G : UnitaryPair p q) (X : Representations.{0} G.pair) (c d : Column) : Prop :=
  ∀ (μ : Dominant p q) (x : Angular.Weight p) (y : Angular.Weight q),
    (∀ i, μ.val.top i = (x i : ℝ)) → (∀ i, μ.val.bottom i = (y i : ℝ)) →
      (G.Occurs X μ ↔ 0 < alternation c d x y)
end

/-! ## The compact Levi pairing for the two rectangles -/

def splitAt (n p : ℕ) (i : Fin p) : ℕ := if i.val < n then 0 else 1

def groups (c : Column) (p q : ℕ) : Blattner.Groups p q :=
  ⟨splitAt c.r p,splitAt c.s q⟩

theorem row_ordered {k l : Sequence} {n m p : ℕ} (hk : Antitone k) (hl : Antitone l)
    (a b : ℤ) : Blattner.ordered (splitAt n p) (fun i ↦ row a b n m k l i.val) := by
  intro i j hij he
  dsimp only
  simp only [splitAt] at he
  by_cases ht : j.val < n
  · rw [row_left ht,row_left (by omega)]
    exact add_le_add_right (hk hij.le) _
  have hi : n ≤ i.val := by split_ifs at he; omega
  rw [row_right hi,row_right (by omega)]
  exact sub_le_sub_left (hl (by omega)) _

/-- Cauchy multiplicity in the two independent rectangular matrix spaces. -/
def Produces (c d : Column) (z : Blattner.Weight p q) (t : Term c d) : Prop :=
  (∀ i, upperBase c d t.k.f t.l.f i.val = z.1 i) ∧
  (∀ j, lowerBase c d t.l.f t.k.f j.val = z.2 j)

def multiplicity (c d : Column) (z : Blattner.Weight p q) : ℕ :=
  Nat.card {t // Produces c d z t}

theorem support (c d : Column) :
    Blattner.Supported (groups c p q) (multiplicity c d) := by
  intro z hn
  have h : Nonempty {t // Produces c d z t} := by
    by_contra! ht
    exact hn (Nat.card_eq_zero.mpr (.inl ht))
  obtain ⟨t,hu,hv⟩ := h
  constructor
  · rw [← funext hu]
    exact row_ordered t.k.dec t.l.dec _ _
  rw [← funext hv]
  exact row_ordered t.l.dec t.k.dec _ _

theorem at_dot (z : Sequence) (u : Angular.Weight n) (σ : Equiv.Perm (Fin n)) :
    (∀ i, z i.val = Blattner.dot u σ i) ↔ At z u σ := by
  simp only [At,Blattner.dot]
  exact forall_congr' fun _ ↦ by omega

theorem produces_dot (x : Angular.Weight p) (y : Angular.Weight q)
    (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) (t : Term c d) :
    Produces c d (Blattner.dot x σ,Blattner.dot y τ) t ↔
      At t.upper x σ ∧ At t.lower y τ := by
  simp only [Produces,(bases t).1,(bases t).2,at_dot]

theorem sum_eq (x : Angular.Weight (c.r+d.r)) (y : Angular.Weight q) :
    Blattner.alternating (x,y) (multiplicity c d) = alternation c d x y := by
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro τ _
  rw [contribution_eq]
  let S := {t // Produces c d (Blattner.dot x σ,Blattner.dot y τ) t}
  have hu : Subsingleton S := by
    refine ⟨fun s t ↦ Subtype.ext (at_most_one (a := x) (σ := σ) ?_ ?_)⟩
    · exact ((produces_dot x y σ τ s.val).mp s.property).1
    exact ((produces_dot x y σ τ t.val).mp t.property).1
  change _ * (Nat.card S : ℤ) = _
  split
  · rename_i h
    obtain ⟨t,ht⟩ := h
    have hn : Nonempty S := ⟨t,(produces_dot x y σ τ t).mpr ht⟩
    rw [Nat.card_unique,Int.natCast_one,mul_one]
  rename_i h
  have he : IsEmpty S := ⟨fun t ↦ h ⟨t.val,(produces_dot x y σ τ t.val).mp t.property⟩⟩
  rw [Nat.card_eq_zero.mpr (.inl he),Int.natCast_zero,mul_zero]

def Pairing (G : UnitaryPair p q) (X : Representations.{0} G.pair) (c d : Column) : Prop :=
  ∀ (μ : Dominant p q) (x : Angular.Weight p) (y : Angular.Weight q),
    (∀ i, μ.val.top i = (x i : ℝ)) → (∀ i, μ.val.bottom i = (y i : ℝ)) →
      Blattner.EulerPairing (groups c p q) (x,y) (multiplicity c d) (G.multiplicity X μ)

theorem signed (hs : Signature [c,d] p q) (hc : X.IsHarishChandra) (h : Pairing G X c d) :
    Signed G X c d := by
  obtain ⟨rfl,rfl⟩ := signature.mp hs
  intro μ x y hx hy
  rw [← positive_multiplicity hc,← Int.natCast_pos,
    (h μ x y hx hy).blattner (support _ _),sum_eq]

section
/-! ## Support, the trivial upper type and positivity in the signed sum -/

variable {x : Angular.Weight p} {y : Angular.Weight q}

theorem contributes (h : 0 < alternation c d x y) :
    ∃ t : Term c d, Hits p t.upper x ∧ Hits q t.lower y := by
  obtain ⟨σ,_,hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  obtain ⟨τ,_,hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ
  rw [contribution_eq] at hτ
  split at hτ
  next ht =>
    obtain ⟨t,h₁,h₂⟩ := ht
    exact ⟨t,⟨σ,h₁⟩,τ,h₂⟩
  exact False.elim (hτ rfl)

theorem positive (hy : Antitone y) (h : ∃ t : Term c d, t.Matches y)
    (hd : ∀ t : Term c d, t.Matches y → Decreases (c.r+d.r) t.upper ∧ Decreases q t.lower) :
    alternation c d (0 : Angular.Weight (c.r+d.r)) y = 1 := by
  let x : Angular.Weight (c.r+d.r) := 0
  have hx : Antitone x := fun _ _ _ ↦ le_rfl
  have he {t : Term c d} {σ : Equiv.Perm (Fin (c.r+d.r))} {τ : Equiv.Perm (Fin q)}
      (hu : At t.upper x σ) (hl : At t.lower y τ) : σ = 1 ∧ τ = 1 := by
    have ht := hd t ⟨⟨σ,hu⟩,τ,hl⟩
    exact ⟨hu.id_of_decreasing hx ht.1,hl.id_of_decreasing hy ht.2⟩
  have hz (σ : Equiv.Perm (Fin (c.r+d.r))) (τ : Equiv.Perm (Fin q))
      (hn : ¬(σ = 1 ∧ τ = 1)) : contribution c d x y σ τ = 0 := by
    rw [contribution_eq,if_neg]
    rintro ⟨t,hu,hl⟩
    exact hn (he hu hl)
  obtain ⟨t,⟨σ,hu⟩,τ,hl⟩ := h
  obtain ⟨rfl,rfl⟩ := he (t := t) hu hl
  rw [alternation,Blattner.identity_sum hz,contribution_eq,if_pos ⟨t,hu,hl⟩]
  simp

theorem signed_euler (hs : Signature [c,d] p q)
    (hc : X.IsHarishChandra) (hi : Nontrivial X.V → X.IsIrreducible)
    (h : Signed G X c d) : Euler G X c d := by
  obtain ⟨rfl,rfl⟩ := signature.mp hs
  constructor
  · intro hn
    obtain ⟨_,_,μ,⟨u,_,hu⟩,⟨v,_,hv⟩,ho⟩ := some_type hc (hi hn)
    obtain ⟨t,ht,ht'⟩ := contributes ((h μ u v hu hv).mp ho)
    refine ⟨t,ht.regular ?_,ht'.regular ?_⟩
    · intro i j hij
      have he := μ.property.1 hij
      rw [hu,hu] at he
      exact_mod_cast he
    intro i j hij
    have he := μ.property.2.1 hij
    rw [hv,hv] at he
    exact_mod_cast he
  · intro γ ho
    obtain ⟨hm,ho⟩ := (containsLower_iff hc).mp ho
    obtain ⟨t,hu,hv⟩ := contributes ((h (dominantLower _ hm) 0 γ
      (fun _ ↦ by simp [dominantLower,lowerType]) (fun _ ↦ rfl)).mp ho)
    exact ⟨hm,t,hu,hv⟩
  intro γ hm ht hd
  refine (containsLower_iff hc).mpr ⟨hm,(h _ 0 γ
    (fun _ ↦ by simp [dominantLower,lowerType]) (fun _ ↦ rfl)).mpr ?_⟩
  rw [positive hm ht hd]
  exact zero_lt_one
end

end Two
end

section
open Finset
variable {p q a b n m : ℕ} {J : Columns} {G : UnitaryPair p q}
  {X Y : Representations.{0} G.pair} {M : ℤ} {x y : Row}
namespace Rectangles.Adjacent
open Two
variable {c d : Column}
local notation "z₀" => (0 : Fin 2)
local notation "z₁" => (1 : Fin 2)

/-! ## The two cross terms of an adjacent pair of columns -/

def system (c d : Column) : System [c,d] where
  first := ⟨z₀,z₁,by change (0:Fin 2) ≠ 1; decide⟩
  second := ⟨z₁,z₀,by change (1:Fin 2) ≠ 0; decide⟩
  distinct := Or.inl (by change (0:Fin 2) ≠ 1; decide)
  covers := by
    intro i j h _ _
    exact (by decide : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) i j h

theorem apart : Apart (system c d) .line := by
  exact ⟨fun h ↦ False.elim ((by decide : (0:Fin 2) ≠ 1) h),
    fun h ↦ False.elim ((by decide : (1:Fin 2) ≠ 0) h)⟩

theorem split (h : Signature [c,d] p q) : Split [c,d] (Two.groups c p q) := by
  refine ⟨h.1.symm,h.2.symm,?_,?_⟩
  · intro k i hl hr
    change Fin 2 at k
    fin_cases k <;> simp [upper,Two.groups,Two.splitAt] at * <;> assumption
  intro k i hl hr
  change Fin 2 at k
  fin_cases k <;> simp [lower,Two.groups,Two.splitAt] at * <;> assumption

theorem count (R : System J) (z : Blattner.Weight p q) :
    coefficients R .line z =
      Nat.card {t // Fits R .line (List.ofFn z.1) (List.ofFn z.2) t} := by
  let U := {t | Fits R .line (List.ofFn z.1) (List.ofFn z.2) t}
  change _ = Nat.card U
  rw [Nat.card_coe_set_eq,← finsum_one]
  apply finsum_congr
  intro t
  change (if t ∈ U then 1 else (0:ℕ)) = _
  by_cases ht : t ∈ U <;> simp [ht]

theorem both (R : System [c,d]) (t : R.Terms) :
    Fits R .line x y t ↔
      (piece [c,d] z₀ x y = (tops R t z₀,bots R t z₀) ∧
       piece [c,d] z₁ x y = (tops R t z₁,bots R t z₁)) := by
  refine ⟨fun h ↦ ⟨h z₀ (fun h ↦ nomatch h),h z₁ (fun h ↦ nomatch h)⟩,?_⟩
  rintro ⟨h₁,h₂⟩ i _
  rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) i with h|h
  · exact h.symm ▸ h₁
  exact h.symm ▸ h₂

/-! ## Reading the Schur and dual Schur factors on each row -/

theorem split_row (x : Fin p → ℤ) (h : n + m = p) (u v : ℤ) (f g : Sequence) :
    ((List.ofFn x).take n = List.ofFn (fun i : Fin n ↦ u + f i) ∧
      ((List.ofFn x).drop n).take m = List.ofFn (fun i : Fin m ↦ v + -g (m-1-i))) ↔
      ∀ i, row u v n m f g i.val = x i := by
  subst p
  rw [List.ofFn_add]
  have hl {a : Fin n → ℤ} {b : Fin m → ℤ} :
      (List.ofFn a ++ List.ofFn b).take n = List.ofFn a ∧
      ((List.ofFn a ++ List.ofFn b).drop n).take m = List.ofFn b := by
    simp
  rw [hl.1,hl.2]
  constructor
  · rintro ⟨ha,hb⟩ i
    have e₁ := List.ofFn_injective ha
    have e₂ := List.ofFn_injective hb
    by_cases hi : i.val < n
    · rw [row,if_pos hi]
      exact (congrFun e₁ ⟨i.val,hi⟩).symm
    let j : Fin m := ⟨i.val - n,by omega⟩
    have hej : Fin.natAdd n j = i := by ext; simp [j]; omega
    have he := congrFun e₂ j
    rw [hej] at he
    rw [row,if_neg hi,he,show n+m-1-i.val = m-1-j.val by dsimp only [j]; omega,sub_eq_add_neg]
  intro ha
  constructor
  · congr 1
    funext i
    exact (ha _).symm.trans (if_pos i.isLt)
  congr 1
  funext i
  have he := ha (Fin.natAdd n i)
  simp only [row,Fin.val_natAdd] at he
  rw [if_neg (by omega),show n+m-1-(n+i.val) = m-1-i.val by omega,sub_eq_add_neg] at he
  exact he.symm

theorem at_zero (t : Two.Term c d) :
    tops (system c d) (t.k,t.l) z₀ =
      List.ofFn (fun i : Fin c.r ↦ exponent [c,d] z₀ + d.s + t.k.f i) ∧
    bots (system c d) (t.k,t.l) z₀ =
      List.ofFn (fun i : Fin c.s ↦ exponent [c,d] z₀ + d.r + t.l.f i) := by
  simp [tops,bots,system,Space.atTop,Space.upperWeight,Space.atBottom,Space.lowerWeight,
    weight,topBase,botBase,upper,lower]

theorem at_one (t : Two.Term c d) :
    tops (system c d) (t.k,t.l) z₁ =
      List.ofFn (fun i : Fin d.r ↦ exponent [c,d] z₁ - c.s + -t.l.f (d.r-1-i)) ∧
    bots (system c d) (t.k,t.l) z₁ =
      List.ofFn (fun i : Fin d.s ↦ exponent [c,d] z₁ - c.r + -t.k.f (d.s-1-i)) := by
  simp [tops,bots,system,Space.atTop,Space.upperWeight,Space.atBottom,Space.lowerWeight,
    weight,topBase,botBase,upper,lower]

/-! ## The compact pairing for two adjacent columns -/

theorem fit_iff (hs : Signature [c,d] p q) (z : Blattner.Weight p q) (t : Term c d) :
    Fits (system c d) .line (List.ofFn z.1) (List.ofFn z.2) (t.k,t.l) ↔ Two.Produces c d z t := by
  have hu : c.r+d.r = p := by simpa [upper] using hs.1
  have hv : c.s+d.s = q := by simpa [lower] using hs.2
  rw [both,(at_zero t).1,(at_zero t).2,(at_one t).1,(at_one t).2]
  unfold Two.Produces upperBase lowerBase
  rw [← split_row z.1 hu,← split_row z.2 hv]
  simp [piece,upper,lower]
  exact and_and_and_comm

def correspondence (hs : Signature [c,d] p q) (z : Blattner.Weight p q) :
    {t // Fits (system c d) .line (List.ofFn z.1) (List.ofFn z.2) t} ≃
    {t // Two.Produces c d z t} where
  toFun t := ⟨⟨t.val.1,t.val.2⟩,(fit_iff hs z ⟨_,_⟩).mp t.property⟩
  invFun t := ⟨(t.val.k,t.val.l),(fit_iff hs z _).mpr t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem equals (hs : Signature [c,d] p q) :
    @coefficients p q _ (system c d) .line = Two.multiplicity c d := by
  funext z
  rw [count]
  exact Nat.card_congr (correspondence hs z)

theorem pairing (hs : Signature [c,d] p q) (hc : X.IsHarishChandra)
    {P : Parabolic G [c,d]} {Z : Representations.{0} P.pair}
    (hp : P.character Z) (hz : Concentrated P Z)
    (he : Nonempty (X ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket P.N.degree).obj Z)) :
    Two.Pairing G X c d := by
  intro μ x y hx hy
  rw [← equals hs]
  exact External.compact_euler (system c d) .line hp apart hz hc he
    (split hs) μ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩

end Rectangles.Adjacent
end

/-! ## The two-column Euler formula -/

variable {p q : ℕ} {G : UnitaryPair p q} {X : Representations.{0} G.pair} {c d : Column}

theorem two_rectangles (hs : Signature [c,d] p q) (ha : Admissible [c,d])
    (hx : Induces G [c,d] X) : Two.Euler G X c d := by
  have hc := hx.hc hs ha
  obtain ⟨P,Z,hp,he⟩ := hx
  obtain ⟨hz,hi⟩ := External.trapa P Z hs (admissible_iff_mediocre.mp ha) hp
  exact Two.signed_euler hs hc (fun hn ↦ (hi he hn).2)
    (Two.signed hs hc (Rectangles.Adjacent.pairing hs hc hp hz he))

end Upq.Aq

end
