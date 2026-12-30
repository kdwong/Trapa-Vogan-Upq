import Upq.Aq.LowerExtraction

/-! # Noncompact factors in the compact Euler formula

Coordinates on different factors contribute the determinant times
the symmetric algebra. Opposite compact rows of the same factor
contribute the uncancelled part of its Weyl denominator. -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
namespace Upq.Aq.Pf
open Angular
open scoped Classical
variable {p q n h : ℕ} {G : UnitaryPair p q} {X : Representations.{0} G.pair}
  {I J U V : Columns} {w c : Column} {D S T : Rows} {A : Order q} {s : Table q}
  {t a b k r z : ℤ} {f g : ℤ → ℤ} {α β : Type} {L E : Multiset ℤ}
variable (P : Laurent q) (Y : Torus q)

def rootFactor (a b : ℤ) (y : ℂ) : Rat :=
  if a < b then RatFunc.X / RatFunc.C y * (1 - RatFunc.X / RatFunc.C y)⁻¹
  else (if b < a then RatFunc.C y / RatFunc.X else 1) * (1 - RatFunc.C y / RatFunc.X)⁻¹

def orientation (a b : ℤ) : ℂ := if a < b then 1 else -1

@[simp] theorem orientation_ne (a b : ℤ) : orientation a b ≠ 0 := by
  unfold orientation; split <;> simp

theorem exchange_denominator {y : ℂ} (hy : y ≠ 0) :
    ((1 - RatFunc.C y / RatFunc.X)⁻¹ : Rat) = -RatFunc.X / RatFunc.C y * geo y := by
  have h := rat_nz hy
  have h₀ : (RatFunc.X : Rat) ≠ 0 := RatFunc.X_ne_zero
  have h₁ := sub_ne_zero.mpr (rat_ne y)
  have h₂ := sub_ne_zero.mpr (rat_ne y).symm
  unfold geo
  field_simp
  ring

theorem root_identity (a b : ℤ) {y : ℂ} (hy : y ≠ 0) :
    rootFactor a b y = RatFunc.C (orientation a b * y ^ (-step a b)) *
      (RatFunc.X ^ step a b * geo y) := by
  have h := rat_nz hy
  have h₀ : (RatFunc.X : Rat) ≠ 0 := RatFunc.X_ne_zero
  unfold rootFactor orientation step
  rcases lt_trichotomy a b with h|rfl|h'
  · simp only [if_pos h,if_pos h.le,zpow_one,one_mul,zpow_neg,map_inv₀]
    simp only [geo,div_eq_mul_inv]
    ring
  · rw [exchange_denominator hy]
    simp [div_eq_mul_inv]
    ring
  simp only [if_neg h'.not_gt,if_pos h',if_neg h'.not_ge,neg_zero,zpow_zero,
    mul_one,map_neg,map_one,one_mul,exchange_denominator hy]
  field_simp

theorem power_sum {K : Type} [Field K] {y : K} (hy : y ≠ 0)
    (S : Finset α) (e : α → ℤ) : (∏ j ∈ S, y ^ (e j)) = y ^ (∑ j ∈ S, e j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [prod_insert hi,sum_insert hi,ih,zpow_add₀ hy]

def rowScale (Y : Torus q) (a : ℤ) (b : Fin q → ℤ) :=
  ∏ j, orientation a (b j) * Y.y j ^ (-step a (b j))

theorem rowProduct (a : ℤ) (b : Fin q → ℤ) (u : ℤ) :
    RatFunc.X ^ u * ∏ j, rootFactor a (b j) (Y.y j) =
      rowScale Y a b • (RatFunc.X ^ (u+∑ j, step a (b j)) * ∏ j, geo (Y.y j)) := by
  have h₀ : (RatFunc.X : Rat) ≠ 0 := RatFunc.X_ne_zero
  simp only [root_identity _ _ (Y.nz _),prod_mul_distrib,← map_prod,power_sum h₀,
    rowScale,Algebra.smul_def,RatFunc.algebraMap_eq_C,zpow_add₀ h₀]
  ring

theorem earlier_sum (a : ℤ) (b : Fin q → ℤ) :
    (∑ j, step a (b j)) + ((univ.filter (fun j ↦ b j < a)).card:ℤ) = q := by
  have he : ((univ.filter (fun j ↦ b j < a)).card:ℤ) =
      ∑ j, if b j < a then (1:ℤ) else 0 := (sum_boole _ _).symm
  rw [he,← sum_add_distrib]
  have hh (j : Fin q) : step a (b j) + (if b j < a then 1 else 0) = 1 := by
    unfold step; split_ifs <;> omega
  simp [hh]

/-! ## Torus form of the compact Euler formula before alternation in the lower row -/

section
variable [Fintype α] [DecidableEq α]
variable (C : α → ℤ) (B : Fin q → ℤ) (u : α → ℤ) (v : Fin q → ℤ)

/-- Subtract the full half-sum in refined order, then add the integral
compact Weyl shift in the row of the slot. The argument l counts the
preceding slots of the opposite compact row. -/
def base (p q : ℕ) (x : ℤ) (i l : ℕ) :=
  x + 1 - ((p:ℤ)+q) + (i+l:ℕ) + (p-1-(i:ℤ))

theorem base_eq (p q : ℕ) (x : ℤ) (i l : ℕ) :
    base p q x i l = x - q + l := by unfold base; omega

def upperBase (J : α → ℕ) (i : α) :=
  base (Fintype.card α) q (u i) (J i) (univ.filter (fun j ↦ B j < C i)).card
def lowerBase (j : Fin q) :=
  base q (Fintype.card α) (v j) j.val (univ.filter (fun i ↦ C i ≤ B j)).card

def rawMatrix (J : α → ℕ) (b : α → ℤ) : Matrix α α ℂ :=
  Matrix.of fun i j ↦ P.take Y (fun l ↦ B l < C i) (b j)
    (RatFunc.X ^ upperBase C B u J i * ∏ l, rootFactor (C i) (B l) (Y.y l))

def rawTerm (J : α → ℕ) (b : α → ℤ) :=
  (rawMatrix P Y C B u J b).det * torusPower Y (lowerBase C B v)

def rowMatrix (b : α → ℤ) : Matrix α α ℂ :=
  Matrix.of fun i j ↦ P.row Y (fun l ↦ B l < C i) (b j - u i)

def commonSign (C : α → ℤ) (B : Fin q → ℤ) := ∏ i, ∏ j, orientation (C i) (B j)

omit [DecidableEq α] in
theorem commonSign_ne : commonSign C B ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ ↦ prod_ne_zero_iff.mpr fun _ _ ↦ orientation_ne _ _

theorem upper_extract (J : α → ℕ) (b : α → ℤ) :
    (rawMatrix P Y C B u J b).det =
      (∏ i, rowScale Y (C i) B) * (rowMatrix P Y C B u b).det := by
  rw [← Matrix.det_mul_column]
  congr 1
  ext i j
  have he : upperBase C B u J i + (∑ l, step (C i) (B l)) = u i := by
    rw [upperBase,base_eq]
    have := earlier_sum (C i) B
    omega
  rw [rawMatrix,Matrix.of_apply,rowProduct,he,map_smul,smul_eq_mul,P.shift]
  rfl

omit [DecidableEq α] in
theorem lower_extract :
    (∏ i, rowScale Y (C i) B) * torusPower Y (lowerBase C B v) =
      commonSign C B * torusPower Y (fun j ↦ v j - Fintype.card α) := by
  unfold rowScale torusPower commonSign
  simp only [prod_mul_distrib]
  rw [mul_assoc]
  apply congrArg
  rw [prod_comm,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rw [power_sum (Y.nz j),← zpow_add₀ (Y.nz j),sum_neg_distrib,lowerBase,base_eq]
  have ht : ∑ i, step (C i) (B j) = ((univ.filter fun i ↦ C i ≤ B j).card:ℤ) := sum_boole _ _
  rw [ht]
  congr 1
  omega

theorem raw_reduce (J : α → ℕ) (b : α → ℤ) :
    rawTerm P Y C B u v J b =
      commonSign C B * ((rowMatrix P Y C B u b).det *
        torusPower Y (fun j ↦ v j - Fintype.card α)) := by
  rw [rawTerm,upper_extract,mul_comm (∏ i, _),mul_assoc,lower_extract]
  ring

end

/-! ## The last pure upper factor and the shifted upper test -/

def coordinates (q h : ℕ) : Index q h → ℕ :=
  Sum.elim Fin.val (fun j ↦ q+j.val)

def upperTags (h : ℕ) (I : Columns) (s : Table q) : Index q h → ℤ :=
  Sum.elim (up s) (fun _ ↦ I.length)

def upperValues (w : Column) (k : ℤ) (f : ℤ → ℤ) (s : Table q) (τ : Perm (Fin w.r)) :
    Index q w.r → ℤ :=
  Sum.elim (fun i ↦ f (upperAt s i).2 + k) (fun j ↦ f (line w.high (τ j)) + k)

def lowerValues (k : ℤ) (f : ℤ → ℤ) (s : Table q) (j : Fin q) :=
  f (lowerAt s j).2 + k

def upperTest (p : ℕ) (w : Column) (f : ℤ → ℤ) (i : Index q w.r) :=
  p - Laurent.index (distanceList w f) i

theorem cover_distance (hw : Cover p q I w k) (f : ℤ → ℤ) (x : ℤ) :
    distance w f x = p - (f x + k) := by
  have := hw.count
  have := hw.low
  rw [distance,Column.high,Column.size,hw.pure,add_zero]
  omega

theorem tail_cut (hs : Layout I s) :
    (fun j ↦ down s j < (I.length:ℤ)) = afterAll q := by
  funext j
  exact propext (iff_true_intro (by simpa [down,lowerAt] using (mem_cells (hs.mem (.inr j))).2.1))

theorem matrix_rows (hw : Cover p q I w k) (hs : Layout I s) (f : ℤ → ℤ)
    (τ : Perm (Fin w.r)) :
    rowMatrix P Y (upperTags w.r I s) (down s) (upperValues w k f s τ) (upperTest p w f) =
      (Matrix.fromRows (P.sample Y (firstRow w f s) (distanceList w f) (cuts s))
        (P.tailRows Y (distanceList w f) (afterAll q))).submatrix
          ((1 : Perm (Fin q)).sumCongr τ) id := by
  ext (i|i) j
  · change P.row _ (cuts s i) (_ - (f (upperAt s i).2 + k)) =
      P.row _ _ (distance w f (upperAt s i).2 - _)
    rw [cover_distance hw,upperTest,id_eq]
    congr 1
    omega
  change P.row _ (fun j ↦ down s j < (I.length:ℤ)) (_ - (f (line w.high (τ i)) + k)) =
    P.row _ _ (distance w f (line w.high (τ i)) - _)
  rw [tail_cut hs,cover_distance hw,upperTest,id_eq]
  congr 1
  omega

theorem lower_values (hw : Cover p q I w k) (s : Table q) (f : ℤ → ℤ) :
    torusPower Y (fun j ↦ lowerValues k f s j - Fintype.card (Index q w.r)) =
      lowerPart w f s Y := by
  unfold lowerPart
  apply congrArg
  funext j
  rw [lastRow,cover_distance hw,lowerValues]
  simp only [Index,Fintype.card_sum,Fintype.card_fin]
  have := hw.count
  omega

def term (P : Laurent q) (I : Columns) (w : Column) (k : ℤ) (f : ℤ → ℤ)
    (s : Table q) (τ : Perm (Fin w.r)) (b : Index q w.r → ℤ) (Y : Torus q) :=
  rawTerm P Y (upperTags w.r I s) (down s) (upperValues w k f s τ)
    (lowerValues k f s) (coordinates q w.r) b

theorem term_eq (hw : Cover p q I w k) (hs : Layout I s) (f : ℤ → ℤ) (τ : Perm (Fin w.r)) :
    term P I w k f s τ (upperTest p w f) =
      (commonSign (upperTags w.r I s) (down s) * ε τ) • extracted P w f s := by
  funext Y
  rw [term,raw_reduce,matrix_rows P Y hw hs,lower_values Y hw,Matrix.det_permute]
  change _ * ((ε ((1 : Perm (Fin q)).sumCongr τ)) * _ * _) = _ * extracted _ _ _ _ _
  rw [ε_sum,ε_one,one_mul,extracted]
  ring

/-! ## Evaluation of the Weyl sum at the prescribed upper test -/

def eulerSum (P : Laurent q) (H : Weyl q) (I : Columns) (w : Column) (k : ℤ) (f : ℤ → ℤ)
    (s : Table q) (b : Index q w.r → ℤ) (L : Multiset ℤ) : ℂ :=
  ∑ σ : Perm (Pos q), if SameColors (s ∘ σ) s then
    ∑ τ : Perm (Fin w.r), ε σ * ε τ * H.take L (term P I w k f (s ∘ σ) τ b) else 0

theorem common_same (I : Columns) (h : ℕ) {v : Table q} (he : SameColors s v) :
    commonSign (upperTags h I s) (down s) = commonSign (upperTags h I v) (down v) := by
  obtain ⟨hl,hr⟩ := same_colors_iff.mp he
  rw [upperTags,upperTags,hl,hr]

theorem exact_term (H : Weyl q) (hw : Cover p q I w k) (hs : Layout I s)
    (hf : Inflation f) (hl : L.card = q)
    (σ : Perm (Pos q)) (he : SameColors (s ∘ σ) s) (τ : Perm (Fin w.r)) :
    ε σ * ε τ * H.take L (term P I w k f (s ∘ σ) τ (upperTest p w f)) =
      commonSign (upperTags w.r I s) (down s) *
        (ε σ * pairingSum (s ∘ σ) (contribution H.K (originAt p q k) f L)) := by
  rw [term_eq P hw (hs.permute σ),map_smul,smul_eq_mul,common_same _ _ he,
    extraction P H hw (hs.permute σ) hf hl]
  rcases ε_cases τ with h|h <;> rw [h] <;> ring

def scalar (w : Column) (I : Columns) (s : Table q) :=
  (Fintype.card (Perm (Fin w.r)):ℂ) * commonSign (upperTags w.r I s) (down s)

theorem scalar_ne (w : Column) (I : Columns) (s : Table q) : scalar w I s ≠ 0 :=
  mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero) (commonSign_ne _ _)

theorem evaluate_euler (H : Weyl q) (hw : Cover p q I w k) (hs : Layout I s)
    (hf : Inflation f) (hl : L.card = q) :
    eulerSum P H I w k f s (upperTest p w f) L =
      scalar w I s * alternant s (contribution H.K (originAt p q k) f L) := by
  rw [eulerSum,alternant,mul_sum]
  apply sum_congr rfl
  intro σ _
  by_cases he : SameColors (s ∘ σ) s
  · rw [if_pos he,if_pos he]
    simp only [exact_term P H hw hs hf hl σ he,sum_const,card_univ,nsmul_eq_mul,scalar,mul_assoc]
  rw [if_neg he,if_neg he,mul_zero]

theorem euler_character (H : Weyl q) (hw : Cover p q I w k) (hs : Ordered I s)
    (hf : Inflation f) (hl : L.card = q) :
    eulerSum P H I w k f s (upperTest p w f) L = 0 ↔
      Character H.K (originAt p q k) f I s L = 0 := by
  rw [evaluate_euler P H hw hs.array hf hl,mul_eq_zero,or_iff_right (scalar_ne _ _ _),
    alternant_zero,hs.heads,Character]

end Upq.Aq.Pf

end
