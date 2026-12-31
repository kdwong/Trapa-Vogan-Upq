import Upq.Aq.RectangularCauchy
import Upq.Aq.Transitivity

/-! # The noncompact rectangles of an ordered block parabolic

A rectangle joins an upper row in one block to a lower row in
another. The earlier block contributes a Schur factor and the later
one its dual. Either dimension may be zero. -/

noncomputable section
open ClassicalFPP CategoryTheory Finset
open scoped Classical
namespace Upq.Aq
variable {p q a b n m : ℕ} {J : Columns} {G : UnitaryPair p q}
  {X Y : Representations.{0} G.pair} {M : ℤ} {x y : Row}

namespace Rectangles
open Two

structure Space (J : Columns) where
  u : Fin J.length
  d : Fin J.length
  diff : u ≠ d

structure System (J : Columns) where
  first : Space J
  second : Space J
  distinct : first.u ≠ second.u ∨ first.d ≠ second.d
  covers : ∀ i j : Fin J.length, i ≠ j → 0 < J[i].r → 0 < J[j].s →
    (i = first.u ∧ j = first.d) ∨ (i = second.u ∧ j = second.d)

variable (A : Space J) (R : System J)

abbrev Space.Partition := Part J[A.u].r J[A.d].s
abbrev System.Terms := R.first.Partition × R.second.Partition

/-- The partition or its contragredient, padded to the given size. -/
def weight (f : Sequence) (m : ℕ) (i j : Fin n) (l : ℕ) :=
  if i < j then f l else -f (m-1-l)

def Space.upperWeight (u : Sequence) (i : Fin J.length) (l : ℕ) :=
  if i = A.u then weight u J[i].r i A.d l else 0

def Space.lowerWeight (v : Sequence) (i : Fin J.length) (l : ℕ) :=
  if i = A.d then weight v J[i].s i A.u l else 0

def Space.atTop (t : A.Partition) := A.upperWeight t.f

def Space.atBottom (t : A.Partition) := A.lowerWeight t.f

/-- The two coordinates of the character times the determinant
of the noncompact nilradical. -/
def topBase (J : Columns) (i : Fin J.length) :=
  exponent J i + lower (J.drop (i.val+1)) - lower (J.take i.val)

def botBase (J : Columns) (i : Fin J.length) :=
  exponent J i + upper (J.drop (i.val+1)) - upper (J.take i.val)

def tops (t : R.Terms) (i : Fin J.length) : Row :=
  List.ofFn fun l : Fin J[i].r ↦ topBase J i + R.first.atTop t.1 i l + R.second.atTop t.2 i l

def bots (t : R.Terms) (i : Fin J.length) : Row :=
  List.ofFn fun l : Fin J[i].s ↦ botBase J i + R.first.atBottom t.1 i l + R.second.atBottom t.2 i l

def dualWeight (u v : Sequence) (i : Fin J.length) : Row × Row :=
  (List.ofFn fun l : Fin J[i].r ↦ -A.upperWeight u i (J[i].r-1-l),
   List.ofFn fun l : Fin J[i].s ↦ -A.lowerWeight v i (J[i].s-1-l))

def dual (t : A.Partition) := dualWeight A t.f t.f

def piece (J : Columns) (i : Fin J.length) (x y : Row) : Row × Row :=
  ((x.drop (upper (J.take i.val))).take J[i].r,
    (y.drop (lower (J.take i.val))).take J[i].s)

def untwist (J : Columns) (i : Fin J.length) (x y : Row) : Row × Row :=
  (Row.bump (-(topBase J i)) (piece J i x y).1, Row.bump (-(botBase J i)) (piece J i x y).2)

def Split (J : Columns) (H : Blattner.Groups a b) : Prop :=
  a = upper J ∧ b = lower J ∧
  (∀ (k : Fin J.length) (i : Fin a), upper (J.take k.val) ≤ i.val →
    i.val < upper (J.take k.val) + J[k].r → H.first i = k.val) ∧
  (∀ (k : Fin J.length) (i : Fin b), lower (J.take k.val) ≤ i.val →
    i.val < lower (J.take k.val) + J[k].s → H.second i = k.val)

end Rectangles

/-! ## Compact Euler pairing for two rectangular spaces

At a scalar block the determinant gives the constant term on each
row. At one distinguished block the inducing module may be arbitrary.
Use compact tensor adjunction there, moving both Schur factors to
the test. The two mixed matrix spaces may share a compact factor
only at the distinguished block. -/

namespace Rectangles

def Names (w : Row × Row) (μ : Dominant p q) :=
  w.1.Label μ.val.top ∧ w.2.Label μ.val.bottom

theorem Names.unique {w : Row × Row} {μ ν : Dominant p q} (h : Names w μ) (h' : Names w ν) :
    μ = ν := pair_eq (h.1.equal h'.1) (h.2.equal h'.2)

structure Triple (p q : ℕ) (w u v : Row × Row) where
  test : Dominant p q
  left : Dominant p q
  right : Dominant p q
  hw : Names w test
  hu : Names u left
  hv : Names v right

def adjoint (G : UnitaryPair p q) (X : Representations.{0} G.pair) (w u v : Row × Row) : ℕ :=
  if h : Nonempty (Triple p q w u v) then
    let t := Classical.choice h
    Cauchy.multiplicity G X t.test t.left t.right
  else 0

theorem adjoint_eq {w u v : Row × Row} (t : Triple p q w u v) :
    adjoint G X w u v = Cauchy.multiplicity G X t.test t.left t.right := by
  have h : Nonempty (Triple p q w u v) := ⟨t⟩
  have hw := (Classical.choice h).hw.unique t.hw
  have hu := (Classical.choice h).hu.unique t.hu
  have hv := (Classical.choice h).hv.unique t.hv
  simp only [adjoint,dif_pos h,hw,hu,hv]

inductive Input (J : Columns) where
  | line
  | factor (i : Fin J.length) {r s : ℕ} (L : UnitaryPair r s) (V : Representations.{0} L.pair)

def Input.position : Input J → Option (Fin J.length)
  | .line => none
  | .factor i _ _ => some i

def Input.realizes (P : Parabolic G J) (Z : Representations.{0} P.pair) : Input J → Prop
  | .line => P.character Z
  | .factor i (r := r) (s := s) L V =>
    J[i].r = r ∧ J[i].s = s ∧ V.IsHarishChandra ∧
    ∃ a : Nest.Within P.layout i r s, Nest.Within.Product L P a V Z

variable (R : System J) (D : Input J)
def Apart : Prop :=
  (R.first.u = R.second.u → D.position = some R.first.u) ∧
  (R.first.d = R.second.d → D.position = some R.first.d)

/-- Equality of all the exterior compact labels. -/
def Fits (x y : Row) (t : R.Terms) : Prop :=
  ∀ i : Fin J.length, D.position ≠ some i →
    piece J i x y = (tops R t i,bots R t i)

def interior (x y : Row) (t : R.Terms) : Input J → ℕ
  | .line => 1
  | .factor i L V =>
    adjoint L V (untwist J i x y) (dual R.first t.1 i) (dual R.second t.2 i)

def summand (x y : Row) (t : R.Terms) :=
  if Fits R D x y t then interior R x y t D else 0

/-- Compact Levi multiplicity in the Cauchy expansion. -/
def coefficients (z : Blattner.Weight a b) : ℕ :=
  ∑ᶠ t : R.Terms, summand R D (List.ofFn z.1) (List.ofFn z.2) t


/-! ## The compact Cauchy expansion for a finite family of rectangles -/

abbrev Pair := Row × Row

/-- Evaluation on an integral highest weight, extended by zero. -/
def onType (_G : UnitaryPair p q) (w : Pair) (f : Dominant p q → ℕ) :=
  if h : ∃ μ : Dominant p q, Names w μ then f h.choose else 0

theorem onType_eq {w : Pair} {μ : Dominant p q} (h : Names w μ) (f : Dominant p q → ℕ) :
    onType G w f = f μ := by
  have he : ∃ ν : Dominant p q, Names w ν := ⟨μ,h⟩
  rw [onType,dif_pos he,he.choose_spec.unique h]

/-- Apply a multiplicity functional to a nonempty tensor product,
using complete reducibility at each pair of factors. -/
def schur (G : UnitaryPair p q) : List Pair → (Dominant p q → ℕ) → ℕ
  | [], _ => 0
  | [u], f => onType G u f
  | u :: v :: l, f => onType G u fun α ↦ schur G (v :: l) fun β ↦
      ∑ δ ∈ Cauchy.types G α β, G.tensorMultiplicity α β δ * f δ

def contraction (G : UnitaryPair p q) (X : Representations.{0} G.pair)
    (w : Pair) (l : List Pair) :=
  onType G w fun ξ ↦ schur G l fun δ ↦
    ∑ μ ∈ Cauchy.types G ξ δ, G.tensorMultiplicity ξ δ μ * G.multiplicity X μ

theorem contraction_two (w u v : Pair) :
    contraction G X w [u,v] = adjoint G X w u v := by
  by_cases h : Nonempty (Triple p q w u v)
  · obtain ⟨t⟩ := h
    rw [adjoint_eq t,contraction,onType_eq t.hw,schur,onType_eq t.hu,schur,onType_eq t.hv]
    simp only [Cauchy.multiplicity,mul_sum,mul_assoc]
  rw [adjoint,dif_neg h,contraction]
  by_cases hw : ∃ ξ : Dominant p q, Names w ξ
  · rw [onType_eq hw.choose_spec,schur]
    by_cases hu : ∃ α : Dominant p q, Names u α
    · rw [onType_eq hu.choose_spec,schur]
      have hv : ¬ ∃ β : Dominant p q, Names v β := by
        rintro ⟨β,hβ⟩
        exact h ⟨⟨_,_,β,hw.choose_spec,hu.choose_spec,hβ⟩⟩
      rw [onType,dif_neg hv]
    rw [onType,dif_neg hu]
  rw [onType,dif_neg hw]

variable {ι : Type} [Fintype ι] (A : ι → Space J)

/-- An enumeration of all mixed root spaces. Zero dimensional
rectangles are harmless. Outside the nonscalar block each compact
row meets at most one rectangle. -/
structure Covering (D : Input J) : Prop where
  distinct : Function.Injective (fun j ↦ ((A j).u,(A j).d))
  covers : ∀ i k : Fin J.length, i ≠ k → 0 < J[i].r → 0 < J[k].s →
    ∃ j, (A j).u = i ∧ (A j).d = k
  upper : ∀ j k, j ≠ k → (A j).u = (A k).u → D.position = some (A j).u
  lower : ∀ j k, j ≠ k → (A j).d = (A k).d → D.position = some (A j).d

abbrev Labels := ∀ j, (A j).Partition

/-- At a fixed coordinate, the determinant of the mixed radical
contributes one for every later coordinate of the opposite sign
and minus one for every earlier such coordinate. -/
def determinant (J : Columns) (f : Column → ℕ) (i : Fin J.length) : ℤ :=
  ∑ j : Fin J.length, if i < j then (f J[j] : ℤ)
    else if j < i then -(f J[j] : ℤ) else 0

theorem determinant_eq (J : Columns) (f : Column → ℕ) (i : Fin J.length) :
    determinant J f i = (((J.drop (i.val+1)).map f).sum : ℤ) -
      (((J.take i.val).map f).sum : ℤ) := by
  have total (L : Columns) : (∑ j : Fin L.length, (f L[j] : ℤ)) = ((L.map f).sum : ℤ) := by
    induction L with
    | nil => simp
    | cons c L ih =>
      change (∑ j : Fin (L.length+1), (f (c::L)[j.val] : ℤ)) = _
      rw [Fin.sum_univ_succ]
      simpa using congrArg (fun x : ℤ ↦ (f c : ℤ) + x) ih
  induction J with
  | nil => exact Fin.elim0 i
  | cons c L ih =>
    change Fin (L.length+1) at i
    unfold determinant at *
    change (∑ j : Fin (L.length+1), if i < j then (f (c::L)[j.val] : ℤ)
      else if j < i then -(f (c::L)[j.val] : ℤ) else 0) = _
    cases i using Fin.cases with
    | zero =>
      rw [Fin.sum_univ_succ]
      simpa using total L
    | succ i =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.succ_pos,Fin.succ_lt_succ_iff,Fin.val_succ,Fin.val_zero,
        List.getElem_cons_zero,List.getElem_cons_succ,List.drop_succ_cons,
        List.take_succ_cons,List.map_cons,List.sum_cons,Nat.cast_add,if_true,
        show ¬ i.succ < 0 by simp,if_false]
      exact (congrArg (fun x : ℤ ↦ -(f c : ℤ) + x) (ih i)).trans (by omega)

def removeDet (J : Columns) (i : Fin J.length) (x y : Row) : Pair :=
  (Row.bump (-(exponent J i + determinant J Column.s i)) (piece J i x y).1,
   Row.bump (-(exponent J i + determinant J Column.r i)) (piece J i x y).2)

theorem removeDet_eq (J : Columns) (i : Fin J.length) (x y : Row) :
    removeDet J i x y = untwist J i x y := by
  simp only [removeDet,untwist,topBase,botBase,lower,upper,determinant_eq,← add_sub_assoc]

def scalarRows (u v : ι → Two.Sequence) (i : Fin J.length) : Pair :=
  (List.ofFn fun k : Fin J[i].r ↦ exponent J i + determinant J Column.s i +
    ∑ j, (A j).upperWeight (u j) i k,
   List.ofFn fun k : Fin J[i].s ↦ exponent J i + determinant J Column.r i +
    ∑ j, (A j).lowerWeight (v j) i k)

def scalarLabel (t : Labels A) := scalarRows A (fun i ↦ (t i).f) (fun i ↦ (t i).f)

def scalarProduct (D : Input J) (x y : Row) (t : Labels A) : ℕ :=
  ∏ i ∈ univ.filter (fun i ↦ D.position ≠ some i),
    if piece J i x y = scalarLabel A t i then 1 else 0

def localFactors (l : List ι) (x y : Row) (u v : ι → Two.Sequence) : Input J → ℕ
  | .line => 1
  | .factor i L V =>
    contraction L V (removeDet J i x y) (l.map fun j ↦ dualWeight (A j) (u j) (v j) i)

def localProduct (l : List ι) (x y : Row) (t : Labels A) :=
  localFactors A l x y (fun i ↦ (t i).f) (fun i ↦ (t i).f)

/-- Compact Levi multiplicity of the inducing module times the determinant
and symmetric algebra of the noncompact radical. The two highest weights
of each matrix polynomial algebra vary independently. -/
def symmetric (D : Input J) (l : List ι) (z : Blattner.Weight a b) : ℕ :=
  let x := List.ofFn z.1
  let y := List.ofFn z.2
  Rectangular.symmetricMultiplicity (fun j ↦ J[(A j).u].r) (fun j ↦ J[(A j).d].s)
    fun u v ↦ (∏ i ∈ univ.filter (fun i ↦ D.position ≠ some i),
      if piece J i x y = scalarRows A u v i then 1 else 0) * localFactors A l x y u v D

def expansion (D : Input J) (l : List ι) (z : Blattner.Weight a b) : ℕ :=
  let x := List.ofFn z.1
  let y := List.ofFn z.2
  ∑ᶠ t : Labels A, scalarProduct A D x y t * localProduct A l x y t D

theorem symmetric_eq (D : Input J) (l : List ι) (z : Blattner.Weight a b) :
    symmetric A D l z = expansion A D l z := by
  unfold symmetric
  exact Rectangular.cauchy_product _ _ _

section
variable {D : Input J} {A : ι → Space J}

private theorem weight_injective {f g : Two.Sequence} {i j : Fin n}
    (h : ∀ k : Fin m, weight f m i j k = weight g m i j k) (l : Fin m) : f l = g l := by
  by_cases he : i < j
  · simpa [weight,he] using h l
  have hr : m-1-l.rev.val = l.val := by rw [Fin.val_rev]; omega
  simpa only [weight,if_neg he,hr,neg_inj] using h l.rev

/-- Each rectangle has a scalar endpoint. The row there determines its
entire partition, including the zero padding when either size vanishes. -/
theorem Covering.unique (ha : Covering A D) {s t : Labels A}
    (h : ∀ i, D.position ≠ some i → scalarLabel A s i = scalarLabel A t i) : s = t := by
  funext j
  by_cases hu : D.position ≠ some (A j).u
  · apply Two.Part.eq_of_values
    apply weight_injective (i := (A j).u) (j := (A j).d)
    intro k
    have he := congrFun (List.ofFn_injective (congrArg Prod.fst (h _ hu))) k
    have one (w : Labels A) :
        ∑ l, (A l).upperWeight (w l).f (A j).u k = (A j).upperWeight (w j).f (A j).u k := by
      apply Fintype.sum_eq_single j
      intro l hl
      rw [Space.upperWeight,if_neg (fun he ↦ hu (ha.upper j l (Ne.symm hl) he))]
    simp only [one] at he
    simp only [Space.upperWeight,if_true,add_right_inj] at he
    exact he
  have hd : D.position ≠ some (A j).d := fun h' ↦
    (A j).diff (Option.some.inj ((not_ne_iff.mp hu).symm.trans h'))
  have hv : ∀ k : Fin J[(A j).d].s, (s j).f k = (t j).f k := by
    apply weight_injective (i := (A j).d) (j := (A j).u)
    intro k
    have he := congrFun (List.ofFn_injective (congrArg Prod.snd (h _ hd))) k
    have one (w : Labels A) :
        ∑ l, (A l).lowerWeight (w l).f (A j).d k = (A j).lowerWeight (w j).f (A j).d k := by
      apply Fintype.sum_eq_single j
      intro l hl
      rw [Space.lowerWeight,if_neg (fun he ↦ hd (ha.lower j l (Ne.symm hl) he))]
    simp only [one] at he
    simp only [Space.lowerWeight,if_true,add_right_inj] at he
    exact he
  refine Two.Part.ext (funext fun i ↦ ?_)
  by_cases hi : i < J[(A j).d].s
  · exact hv ⟨i,hi⟩
  rw [(s j).pad i (.inr (le_of_not_gt hi)), (t j).pad i (.inr (le_of_not_gt hi))]

theorem Covering.finite (ha : Covering A D) (l : List ι) (x y : Row) :
    (Function.support fun t ↦ scalarProduct A D x y t * localProduct A l x y t D).Finite := by
  apply Set.Subsingleton.finite
  intro s hs t ht
  apply ha.unique
  intro i hi
  have lab (w : Labels A) (hw : scalarProduct A D x y w * localProduct A l x y w D ≠ 0) :
      piece J i x y = scalarLabel A w i := by
    by_contra hn
    exact hw (by
      rw [scalarProduct,prod_eq_zero (mem_filter.mpr ⟨mem_univ i,hi⟩) (by rw [if_neg hn]),zero_mul])
  exact (lab s hs).symm.trans (lab t ht)

/-- The coefficient in the finite compact test is an ordinary finite sum. -/
def finiteExpansion (ha : Covering A D) (l : List ι) (z : Blattner.Weight a b) : ℕ :=
  let x := List.ofFn z.1
  let y := List.ofFn z.2
  ∑ t ∈ (ha.finite l x y).toFinset, scalarProduct A D x y t * localProduct A l x y t D

theorem finiteExpansion_eq (ha : Covering A D) (l : List ι) (z : Blattner.Weight a b) :
    finiteExpansion ha l z = expansion A D l z :=
  (finsum_eq_sum _ (ha.finite l _ _)).symm

end

def sides : Bool → Space J
  | false => R.first
  | true => R.second

def labelEquiv : R.Terms ≃ Labels (sides R) where
  toFun t := fun b ↦ match b with
    | false => t.1
    | true => t.2
  invFun t := (t false,t true)
  left_inv _ := rfl
  right_inv t := by funext i; cases i <;> rfl

theorem covering (ha : Apart R D) : Covering (sides R) D := by
  constructor
  · intro j k h
    cases j <;> cases k <;> try rfl
    · exact (R.distinct.elim (fun h' ↦ h' (congrArg Prod.fst h))
        (fun h' ↦ h' (congrArg Prod.snd h))).elim
    · exact (R.distinct.elim (fun h' ↦ h' (congrArg Prod.fst h.symm))
        (fun h' ↦ h' (congrArg Prod.snd h.symm))).elim
  · intro i k hik hi hk
    rcases R.covers i k hik hi hk with ⟨h,g⟩|⟨h,g⟩
    · exact ⟨false,h.symm,g.symm⟩
    · exact ⟨true,h.symm,g.symm⟩
  · intro j k hj h
    cases j <;> cases k <;> try contradiction
    · exact ha.1 h
    · exact (ha.1 h.symm).trans (congrArg some h.symm)
  · intro j k hj h
    cases j <;> cases k <;> try contradiction
    · exact ha.2 h
    · exact (ha.2 h.symm).trans (congrArg some h.symm)

theorem scalarLabel_two (t : R.Terms) (i : Fin J.length) :
    scalarLabel (sides R) (labelEquiv R t) i = (tops R t i,bots R t i) := by
  simp only [scalarLabel,scalarRows,Fintype.sum_bool,tops,bots,determinant_eq,topBase,botBase,
    lower,upper,← add_sub_assoc]
  congr 1 <;> apply congrArg List.ofFn <;> funext k <;> rw [← add_assoc,add_right_comm] <;> rfl

theorem expansion_two (z : Blattner.Weight a b) :
    expansion (sides R) D [false,true] z = coefficients R D z := by
  let x := List.ofFn z.1
  let y := List.ofFn z.2
  unfold expansion coefficients
  rw [← finsum_comp_equiv (labelEquiv R)]
  apply finsum_congr
  intro t
  have hl : localProduct (sides R) [false,true] x y (labelEquiv R t) D =
      interior R x y t D := by
    cases D with
    | line => rfl
    | factor i L V =>
      rw [localProduct,localFactors,removeDet_eq]
      exact contraction_two _ _ _
  change scalarProduct _ _ x y _ * localProduct _ _ x y _ _ = summand R D x y t
  rw [hl,summand]
  by_cases h : Fits R D x y t
  · rw [if_pos h,scalarProduct,prod_eq_one,one_mul]
    intro i hi
    rw [scalarLabel_two,if_pos (h i (mem_filter.mp hi).2)]
  · rw [if_neg h,scalarProduct]
    unfold Fits at h
    push Not at h
    obtain ⟨i,hi,he⟩ := h
    rw [prod_eq_zero (mem_filter.mpr ⟨mem_univ i,hi⟩) (by rw [scalarLabel_two,if_neg he]),zero_mul]

end Rectangles

open Rectangles in
/-- Generalized Blattner formula, with multiplicities in the symmetric
algebra measured by the joint highest weight spaces of polynomials. -/
axiom External.blattner {P : Parabolic G J} {Z : Representations.{0} P.pair}
    {ι : Type} [Fintype ι] (A : ι → Space J) (D : Input J) (hD : D.realizes P Z)
    (_ha : Covering A D) (l : List ι) (hn : l.Nodup) (hl : ∀ j, j ∈ l) (hne : l ≠ [])
    (hz : Concentrated P Z) (hc : Y.IsHarishChandra)
    (he : Nonempty (Y ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket P.N.degree).obj Z))
    {B : Blattner.Groups a b} (hs : Split J B)
    (μ : Dominant p q) {x : Fin a → ℤ} {y : Fin b → ℤ}
    (hx : Row.Label (List.ofFn x) μ.val.top) (hy : Row.Label (List.ofFn y) μ.val.bottom) :
    Blattner.EulerPairing B (x,y) (symmetric A D l) (G.multiplicity Y μ)

open Rectangles in
/-- Expansion of the symmetric algebra into Schur pairs. -/
theorem External.blattnerCauchy {P : Parabolic G J} {Z : Representations.{0} P.pair}
    {ι : Type} [Fintype ι] (A : ι → Space J) (D : Input J) (hD : D.realizes P Z)
    (ha : Covering A D) (l : List ι) (hn : l.Nodup) (hl : ∀ j, j ∈ l) (hne : l ≠ [])
    (hz : Concentrated P Z) (hc : Y.IsHarishChandra)
    (he : Nonempty (Y ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket P.N.degree).obj Z))
    {B : Blattner.Groups a b} (hs : Split J B)
    (μ : Dominant p q) {x : Fin a → ℤ} {y : Fin b → ℤ}
    (hx : Row.Label (List.ofFn x) μ.val.top) (hy : Row.Label (List.ofFn y) μ.val.bottom) :
    Blattner.EulerPairing B (x,y) (finiteExpansion ha l) (G.multiplicity Y μ) := by
  rw [funext (finiteExpansion_eq ha l),← funext (symmetric_eq A D l)]
  exact External.blattner A D hD ha l hn hl hne hz hc he hs μ hx hy

open Rectangles in
/-- The two-rectangle specialization with the compact tensor
multiplicity at the distinguished block. -/
theorem External.compact_euler {P : Parabolic G J} {Z : Representations.{0} P.pair}
    (R : System J) (D : Input J) (hD : D.realizes P Z) (ha : Apart R D)
    (hz : Concentrated P Z) (hc : Y.IsHarishChandra)
    (he : Nonempty (Y ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket P.N.degree).obj Z))
    {B : Blattner.Groups a b} (hs : Split J B)
    (μ : Dominant p q) {x : Fin a → ℤ} {y : Fin b → ℤ}
    (hx : Row.Label (List.ofFn x) μ.val.top) (hy : Row.Label (List.ofFn y) μ.val.bottom) :
    Blattner.EulerPairing B (x,y) (coefficients R D) (G.multiplicity Y μ) := by
  have h := External.blattnerCauchy (sides R) D hD (covering R D ha) [false,true]
    (by simp) (by intro j; cases j <;> simp) (by simp) hz hc he hs μ hx hy
  rw [funext (finiteExpansion_eq (a := a) (b := b) (covering R D ha) [false,true]),
    funext (expansion_two (a := a) (b := b) R D)] at h
  exact h

end Upq.Aq

end
