import Mathlib.Topology.Category.LightProfinite.Sequence
import Upq.Aq.RadialTrace

/-! # The dual compact Weyl denominator and the longest permutation -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf
namespace Refine
variable {n p q : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {G : UnitaryPair p q}

section
open Perm

theorem inversion_formula (σ : Perm (Fin q)) : σ.sign = σ.signAux := by
  induction σ using swap_induction_on with
  | one => rw [Perm.sign_one,signAux_one]
  | swap_mul σ x y h ih => rw [Perm.sign_mul,sign_swap h,ih,signAux_mul,signAux_swap h]

theorem longest (q : ℕ) :
    ε (Fin.revPerm (n := q)) = ∏ i : Fin q, ∏ _j > i, (-1:ℂ) := by
  have hf : finPairsLT q = univ.sigma (fun i : Fin q ↦ Iio i) := by
    ext x
    rw [mem_finPairsLT,mem_sigma]
    simp
  have he : (Fin.revPerm (n := q)).sign = ∏ i : Fin q, ∏ _j < i, (-1:ℤˣ) := by
    rw [inversion_formula,signAux,hf,prod_sigma]
    refine prod_congr rfl fun i _ ↦ prod_congr rfl fun j hj ↦ ?_
    exact if_pos (Fin.rev_le_rev.mpr (mem_Iio.mp hj).le)
  rw [ε,he]
  change ((Units.coeHom ℤ (∏ i : Fin q, ∏ _j < i, (-1:ℤˣ)) : ℤ) : ℂ) = _
  have h₁ (i : Fin q) : Iio i = univ.filter (· < i) := by ext; simp
  have h₂ (i : Fin q) : Ioi i = univ.filter (i < ·) := by ext; simp
  simp only [h₁,h₂,prod_filter,map_prod,Int.cast_prod]
  rw [prod_comm]
  refine prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ ?_
  split <;> simp

def lowerDual (Y : Torus q) := ∏ i, ∏ j > i, (1 - Y.y i / Y.y j)

def lowerShift (q : ℕ) (j : Fin q) : ℤ := q - 1 - (j.val:ℤ)

theorem shifted_denominator (Y : Torus q) :
    torusPower Y (lowerShift q) * Contours.denominator Y =
      ε (Fin.revPerm (n := q)) * lowerDual Y := by
  have he (i : Fin q) : Y.y i ^ lowerShift q i = ∏ _j > i, Y.y i := by
    rw [prod_const,← zpow_natCast,Fin.card_Ioi]
    congr 1
    unfold lowerShift
    omega
  simp only [torusPower,he,Contours.denominator,longest,lowerDual,← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ ?_
  have := Y.nz i
  field_simp
end

section
/-! ## The compact test on an unshifted finite torus character -/

open Real
variable (P : Laurent q) (C : α → ℤ) (B : Fin q → ℤ) (Y : Torus q) (e : α ≃ Fin p)

def upperMean (w : Weight α q) : ℂ :=
  (∏ i, circleAverage (fun z : ℂ ↦ z^(w.1 i) *
    ∏ j, Annulus.kernel (C i) (B j) z (Y.y j)) 0 (Annulus.radius (C i) B)) * torusPower Y w.2

def integrate : Formal α q →+ ℂ :=
  AddMonoidAlgebra.liftNC (AddMonoidHom.id ℂ) (fun w ↦ upperMean C B Y w.toAdd)

theorem integrate_eq (hB : Monotone B) (g : Contours.Domain q) (F : Formal α q) :
    integrate C B (Contours.point g) F =
      coefficient (Laurent.coefficients q) C B (Contours.point g) 0 ∅ F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,hx,hy,map_add]
  | single w k =>
    rw [integrate,AddMonoidAlgebra.liftNC_single,single]
    change k * upperMean C B (Contours.point g) w = _
    rw [upperMean,value]
    congr 2
    apply prod_congr rfl
    intro i _
    rw [Annulus.average _ _ _ (Annulus.positive _ _) (Annulus.radii _ _ hB g)]
    simp only [row,rational,inactive,Annulus.kernel]
    rfl

/-- The finite character of weight δ times the negative target pulls
the upper coefficient to degree zero. The lower shift remains a monomial. -/
theorem zero_shift (b : α → ℤ) (F : Formal α q) :
    coefficient P C B Y b ∅ (F * monomial (delta (q := q) e)) =
      coefficient P C B Y 0 ∅
        (F * AddMonoidAlgebra.single ((delta (q := q) e).1-b,0) 1) * torusPower Y (lowerShift q) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul,map_add,hx,hy,add_mul,map_add,add_mul]
  | single w k =>
    rw [monomial,AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.single_mul_single,
      single,single,mul_one,value,value, mul_assoc k _ (torusPower Y (lowerShift q))]
    have hl : torusPower Y (w + delta e).2 = torusPower Y w.2 * torusPower Y (lowerShift q) := by
      unfold torusPower
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun i _ ↦ zpow_add₀ (Y.nz i) _ _
    rw [hl]
    simp only [Prod.snd_add,add_zero,mul_assoc]
    congr 2
    apply prod_congr rfl
    intro i _
    simp only [row,rational,P.shift,Prod.fst_add,Pi.add_apply,Pi.sub_apply,Pi.zero_apply]
    rw [show b i - (w.1 i + (delta (q := q) e).1 i) = 0 - (w.1 i + ((delta (q := q) e).1 i - b i)) by omega]
end

section
/-! ## The ordinary Weyl numerator of the dual compact type -/

open CompactWeights
variable (C : α → ℤ) (B : Fin q → ℤ) (Y : Torus q) (e : α ≃ Fin p)

/-- The character of the dual upper representation in the order e.
The lower entries in these monomials are zero. -/
def dualUpper (q : ℕ) (L : Multiset ℤ) : Formal α q :=
  ∑ b ∈ box p L, AddMonoidAlgebra.single (-(b ∘ e),0)
    ((Module.finrank ℂ ((typeOf p L).weight b)) : ℂ)

def upperDual (q : ℕ) : Formal α q :=
  ∏ a ∈ (univ.filter fun a : α × α ↦ e a.1 < e a.2),
    (1 - monomial (basic a.1 - basic a.2,0))

/-- Weyl character formula for the dual of one compact representation. -/
def DualWeyl (q : ℕ) (u : α → ℤ) : Prop :=
  dualUpper e q (enum u) * upperDual e q =
    ∑ τ : Perm α,
      AddMonoidAlgebra.single ((delta (q := q) e).1 - (shiftedTarget e u ∘ τ),0) (ε τ)

/-- The integrand for compact Euler induction. The opposite compact
denominators at the Levi and the dual compact radical together give
the full dual denominator on each row. -/
def testIntegral (u : α → ℤ) (E : Multiset ℤ) (F : Formal α q) : ℂ :=
  integrate C B Y (F * (dualUpper e q (enum u) * upperDual e q)) *
    (lowerDual Y * Contours.dualCharacter E Y)

def integrand (b : α → ℤ) (E : Multiset ℤ) (F : Formal α q) : ℂ :=
  coefficient (Laurent.coefficients q) C B Y b ∅ F *
    (Contours.denominator Y * Contours.dualCharacter E Y)

theorem dual_shift (b : α → ℤ) (E : Multiset ℤ) (F : Formal α q) (τ : Perm α) :
    integrand C B Y b E (F * monomial (delta (q := q) e)) * ε τ =
      ε (Fin.revPerm (n := q)) *
        (coefficient (Laurent.coefficients q) C B Y 0 ∅ (F *
          AddMonoidAlgebra.single ((delta (q := q) e).1 - b,0) (ε τ)) *
            (lowerDual Y * Contours.dualCharacter E Y)) := by
  rw [integrand,zero_shift, mul_assoc _ (torusPower _ _),
    ← mul_assoc (torusPower _ _) (Contours.denominator _), shifted_denominator]
  rcases ε_cases τ with h|h
  · rw [h]
    ring
  rw [h,AddMonoidAlgebra.single_neg,mul_neg F,map_neg]
  ring

theorem test_eq (hB : Monotone B) (g : Contours.Domain q)
    {u : α → ℤ} (hw : DualWeyl e q u) (E : Multiset ℤ) (F : Formal α q) :
    ε (Fin.revPerm (n := q)) * testIntegral C B (Contours.point g) e u E F =
      ∑ τ : Perm α, ε τ * integrand C B (Contours.point g) (shiftedTarget e u ∘ τ) E
        (F * monomial (delta (q := q) e)) := by
  rw [testIntegral,hw,integrate_eq C B hB g,mul_sum,map_sum,sum_mul,mul_sum]
  apply sum_congr rfl
  intro τ _
  rw [mul_comm (ε τ)]
  exact (dual_shift ..).symm
end

section
open MeasureTheory TopologicalSpace
attribute [local instance] Contours.measurableDomain Contours.borelDomain
variable (C : α → ℤ) (B : Fin q → ℤ)
  (R : α ⊕ Fin q ≃ β) (v : β → Cell) (e : α ≃ Fin p)
local notation "U" => aboveSlots R v
local notation "D" => belowSlots R v
local notation "P" => Laurent.coefficients q
variable {π : Perm β} {W : Multiset (Weight α q)}

/-! ## The normalized Weyl integral over the two rows -/

theorem continuous_test (h : Weyl R v e π W) (b : α → ℤ) (E : Multiset ℤ) :
    Continuous fun g ↦ integrand U D (Contours.point g) b E (shifted U D e W) := by
  simp only [integrand,refined _ _ _ R v e h]
  refine Continuous.mul (continuous_const.mul ?_)
    (Contours.continuous_denominator.mul (Contours.continuous_character _))
  refine continuous_finsetSum _ fun σ _ ↦ ?_
  by_cases hs : preserves v σ
  · simp only [if_pos hs]
    exact continuous_const.mul (Contours.continuous_numerator _ _ _ _ _ _)
  simp only [if_neg hs]
  exact continuous_const

def pairing (u : α → ℤ) (E : Multiset ℤ) (F : Formal α q) :=
  ∫ g : Contours.Domain q, testIntegral C B (Contours.point g) e u E F ∂Contours.μ q

theorem evaluation (h : Weyl R v e π W) (hB : Monotone D)
    {u : α → ℤ} (hw : DualWeyl e q u) (E : Multiset ℤ) :
    evaluate P U D (shiftedTarget e u) (Contours.pairWith E q) (shifted U D e W) =
      ε (Fin.revPerm (n := q)) * pairing U D e u E (character W * compact U D e) := by
  let T (τ : Perm α) (Y : Torus q) :=
    integrand U D Y (shiftedTarget e u ∘ τ) E (shifted U D e W)
  have ht : Continuous (fun g : Contours.Domain q ↦
      (∑ τ : Perm α, ε τ • T τ : Torus q → ℂ) (Contours.point g)) := by
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact continuous_finsetSum _ (fun τ _ ↦ continuous_const.mul
      (continuous_test R v e h (shiftedTarget e u ∘ τ) E))
  have he : evaluate P U D (shiftedTarget e u) (Contours.pairWith E q) (shifted U D e W) =
      Contours.ct q (∑ τ : Perm α, ε τ • T τ) := by
    rw [map_sum,evaluate]
    apply sum_congr rfl
    intro τ _
    rw [map_smul,smul_eq_mul]
    rfl
  rw [he,Contours.ct_apply ht,pairing,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with g
  rw [test_eq U D e hB g hw,Finset.sum_apply]
  rfl

/-! ## The compact Levi Weyl measure and the alternating exterior character -/

/-- The value true selects roots in the Levi. The value false selects
roots in its compact nilradical. -/
def upperPart (q : ℕ) (levi : Bool) : Formal α q :=
  ∏ a ∈ (univ.filter fun a : α × α ↦ e a.1 < e a.2) with
    (if levi then C a.1 = C a.2 else C a.1 ≠ C a.2),
      (1 - monomial (basic a.1 - basic a.2,0))

def lowerPart (Y : Torus q) (levi : Bool) :=
  ∏ i, ∏ j ∈ Ioi i with (if levi then B i = B j else B i ≠ B j), (1 - Y.y i / Y.y j)

theorem upper_split (q : ℕ) :
    upperPart C e q true * upperPart C e q false = upperDual e q := by
  simp only [upperPart,upperDual,Bool.false_eq_true,if_false,if_true,ne_eq,prod_filter_mul_prod_filter_not]

theorem lower_split (Y : Torus q) :
    lowerPart B Y true * lowerPart B Y false = lowerDual Y := by
  simp only [lowerPart,lowerDual,← prod_mul_distrib,if_true,Bool.false_eq_true,
    if_false,ne_eq,prod_filter_mul_prod_filter_not]

/-- Haar integral after the compact Levi Weyl formula. The finite
test is the dual compact character times the alternating exterior
character of the compact radical. -/
def compactIntegral (u : α → ℤ) (E : Multiset ℤ) (F : Formal α q) :=
  ∫ g : Contours.Domain q,
    let Y := Contours.point g
    integrate C B Y (F * compact C B e * upperPart C e q true *
      (dualUpper e q (enum u) * upperPart C e q false)) *
      (lowerPart B Y true * (Contours.dualCharacter E Y * lowerPart B Y false)) ∂Contours.μ q

theorem compact_eq (u : α → ℤ) (E : Multiset ℤ) (F : Formal α q) :
    compactIntegral C B e u E F = pairing C B e u E (F * compact C B e) := by
  unfold compactIntegral pairing
  apply integral_congr_ae
  filter_upwards with g
  dsimp only [testIntegral]
  have h₁ : ∀ X Z : Formal α q,
      X * upperPart C e q true * (Z * upperPart C e q false) = X * (Z * upperDual e q) := by
    intro X Z
    rw [mul_assoc,mul_left_comm (upperPart C e q true),upper_split]
  have h₂ : ∀ Y : Torus q, ∀ x : ℂ, lowerPart B Y true * (x * lowerPart B Y false) =
      lowerDual Y * x := by
    intro Y x
    rw [mul_comm x,← mul_assoc,lower_split]
  rw [h₁,h₂]
end

/-! ## Compact Euler induction before Laurent expansion -/

omit [DecidableEq α] in
theorem order_exists {C : α → ℤ} {J : Columns} (hs : Signature J p q)
    (hu : enum C = opens 0 J) :
    ∃ e : α ≃ Fin p, ∀ i j, e i ≤ e j → C i ≤ C j := by
  obtain ⟨g,hg,he⟩ := sorted_enum (opens 0 J) ((opens_card _ _).trans hs.1)
  obtain ⟨e,he'⟩ := enum_equiv (he.trans hu.symm)
  exact ⟨e,fun i j hij ↦ by rw [he']; exact hg hij⟩

/-- The ordinary compact Euler integral. The full Levi character is
kept finite. A noncompact root between distinct blocks contributes
the determinant times the symmetric algebra at the ordered radii.
The only character formulas are the two finite Weyl formulas. -/
structure TraceFormula (G : UnitaryPair p q) (V : EulerMap G) : Prop where
  dual : ∀ {α : Type} [Fintype α] [DecidableEq α]
    (e : α ≃ Fin p) (u : α → ℤ), decreasing e u → DualWeyl e q u
  compact : ∀ {J : Columns}, Signature J p q →
    ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (R : α ⊕ Fin q ≃ β) (v : β → Cell),
      enum (aboveSlots R v) = opens 0 J → enum (belowSlots R v) = closes 0 J →
      Monotone (belowSlots R v) → (enum v).Nodup →
      ∀ (e : α ≃ Fin p), (∀ i j, e i ≤ e j → aboveSlots R v i ≤ aboveSlots R v j) →
      ∃ (π : Perm β) (W : Multiset (Weight α q)),
        Weyl R v e π W ∧
        ∀ u : α → ℤ, decreasing e u → ∀ E : Multiset ℤ, E.card = q →
          compactIntegral (aboveSlots R v) (belowSlots R v) e u E (character W) =
          (sizeWeyl J : ℂ) *
            (mult G (enum u) E (V (opens 0 J) (closes 0 J) (enum v)) : ℂ)

theorem TraceFormula.euler {V : EulerMap G} (h : TraceFormula G V) : CompactEuler G V := by
  intro J hs α β _ _ _ _ R v hu hd ha hn
  obtain ⟨e,he⟩ := order_exists hs hu
  obtain ⟨π,W,hw,ht⟩ := h.compact hs R v hu hd ha hn e he
  refine ⟨e,π,W,he,hw,fun u hm E hE ↦ ?_⟩
  rw [evaluation R v e hw ha (h.dual e u hm),← compact_eq,ht u hm E hE,mul_assoc]


open MeasureTheory

/-- The character of det times the symmetric algebra of a root line.
The series begins with the first power of the root. -/
def detSym (z : ℂ) : ℂ := ∑' n : ℕ, z^(n+1)

def mixedSeries (a b : ℤ) (z u : ℂ) : ℂ :=
  if a < b then detSym (z/u) else if b < a then detSym (u/z) else 1

theorem detSym_eq {z : ℂ} (hz : ‖z‖ < 1) :
    detSym z = z * (1-z)⁻¹ := by
  simp only [detSym,pow_succ',tsum_mul_left,tsum_geometric_of_norm_lt_one hz]

theorem mixedSeries_eq {a b : ℤ} {z u : ℂ} (h : if b < a then ‖u‖ < ‖z‖ else ‖z‖ < ‖u‖) :
    mixedSeries a b z u = Annulus.kernel a b z u := by
  unfold mixedSeries Annulus.kernel
  split
  · next hab =>
    rw [if_neg hab.not_gt] at h
    rw [detSym_eq (by rw [norm_div]; exact (div_lt_one ((norm_nonneg _).trans_lt h)).mpr h)]
  split
  · next hba =>
    rw [if_pos hba] at h
    rw [detSym_eq (by rw [norm_div]; exact (div_lt_one ((norm_nonneg _).trans_lt h)).mpr h)]
  · rfl

open Filter Topology OnePoint

/-- The first N homogeneous pieces of det times the symmetric algebra.
The value at infinity is the full convergent character on the open disk. -/
def partialSym (N : OnePoint ℕ) (z : ℂ) : ℂ :=
  N.elim (detSym z) fun n ↦ ∑ k ∈ range n, z^(k+1)

def tailPower (N : OnePoint ℕ) (z : ℂ) : ℂ :=
  N.elim 0 (fun n ↦ z^n)

theorem partialSym_eq (N : OnePoint ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    partialSym N z = z * (1-z)⁻¹ * (1-tailPower N z) := by
  cases N with
  | infty => simp [partialSym,tailPower,detSym_eq hz]
  | coe n =>
    change ∑ k ∈ range n, z^(k+1) = z * (1-z)⁻¹ * (1-z^n)
    have hn : 1-z ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hz
    simp only [pow_succ',← mul_sum]
    have he := geom_sum_mul z n
    field_simp
    linear_combination -z * he

/-- On a circle of radius strictly below one the tail power converges
uniformly to zero, also when the argument varies. -/
theorem continuous_partialSym {X : Type} [TopologicalSpace X]
    {N : X → OnePoint ℕ} {z : X → ℂ} {r : ℝ} (hN : Continuous N)
    (hz : Continuous z) (he : ∀ x, ‖z x‖ = r) (hr : r < 1) :
    Continuous fun x ↦ partialSym (N x) (z x) := by
  have hlt (x : X) : ‖z x‖ < 1 := (he x).trans_lt hr
  have hn (x) : 1-z x ≠ 0 := sub_ne_zero.mpr fun h ↦ by simpa [← h] using hlt x
  simp only [partialSym_eq _ (hlt _)]
  apply (hz.mul ((continuous_const.sub hz).inv₀ hn)).mul
  apply continuous_const.sub
  rw [continuous_iff_continuousAt]
  intro x
  change Tendsto _ _ (𝓝 (tailPower (N x) (z x)))
  cases h : N x with
  | infty =>
    change Tendsto _ _ (𝓝 (0 : ℂ))
    let f (k : OnePoint ℕ) : ℝ := k.elim 0 (fun n ↦ r^n)
    have hf : Continuous f := (OnePoint.continuous_iff_from_nat _).mpr
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by rw [← he x]; positivity) hr)
    have heq : (fun y ↦ ‖tailPower (N y) (z y)‖) = f ∘ N := by
      funext y
      simp only [Function.comp_apply]
      cases N y with
      | infty => exact norm_zero
      | coe n => exact (norm_pow _ _).trans (by rw [he]; rfl)
    rw [tendsto_zero_iff_norm_tendsto_zero,heq]
    have ht := (hf.comp hN).tendsto x
    rw [Function.comp_apply,h] at ht
    exact ht
  | coe n =>
    have ho : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
      simpa using OnePoint.isOpenMap_coe ({n} : Set ℕ) (isOpen_discrete _)
    apply ((hz.pow n).tendsto x).congr'
    filter_upwards [(hN.tendsto x).eventually (ho.mem_nhds h)] with y hy
    rw [show N y = (n : OnePoint ℕ) from hy]
    rfl

def mixedPartial (N : OnePoint ℕ) (a b : ℤ) (z u : ℂ) : ℂ :=
  if a < b then partialSym N (z/u) else if b < a then partialSym N (u/z) else 1

/-- A truncated root line contributes degrees 1 through n. There is no
root between two coordinates of the same block. -/
def indicesAt (n : ℕ) (a b : ℤ) : Finset ℕ := if a = b then {0} else range n

def rootExponent (a b : ℤ) (k : ℕ) : ℤ :=
  if a < b then ((k+1 : ℕ) : ℤ) else if b < a then -((k+1 : ℕ) : ℤ) else 0

theorem mixedPartial_finite (n : ℕ) (a b : ℤ) (z y : ℂ) :
    mixedPartial n a b z y =
      ∑ k ∈ indicesAt n a b, z ^ rootExponent a b k / y ^ rootExponent a b k := by
  rcases lt_trichotomy a b with h|rfl|h
  · simp only [mixedPartial,partialSym,indicesAt,rootExponent,if_pos h,if_neg h.ne,zpow_natCast,
      ← div_pow]
    rfl
  · simp [mixedPartial,indicesAt,rootExponent]
  · simp only [mixedPartial,partialSym,indicesAt,rootExponent,if_neg h.not_gt,if_pos h,
      if_neg h.ne',zpow_neg,zpow_natCast,inv_div_inv,← div_pow]
    rfl

/-- Coefficient of the zero upper weight in a single row, retaining
the full character in the lower variables. -/
def finiteRow (a : ℤ) (B : Fin q → ℤ) (n : ℕ) (m : ℤ) (Y : Torus q) : ℂ :=
  ∑ s ∈ Fintype.piFinset (fun j ↦ indicesAt n a (B j)),
    let d := fun j ↦ rootExponent a (B j) (s j)
    if m + ∑ j, d j = 0 then (torusPower Y d)⁻¹ else 0

open Real in
theorem finiteRow_eq (a : ℤ) (B : Fin q → ℤ) (n : ℕ) (m : ℤ) (Y : Torus q)
    {r : ℝ} (hr : 0 < r) :
    finiteRow a B n m Y = circleAverage (fun z : ℂ ↦ z^m *
      ∏ j, mixedPartial n a (B j) z (Y.y j)) 0 r := by
  let S := Fintype.piFinset fun j ↦ indicesAt n a (B j)
  let d (s : Fin q → ℕ) := fun j ↦ rootExponent a (B j) (s j)
  let u (s) := m + ∑ j, d s j
  let F (s) := fun z : ℂ ↦ (torusPower Y (d s))⁻¹ • z ^ u s
  have hc (s) (_ : s ∈ S) : CircleIntegrable (F s) 0 r :=
    (ContinuousOn.circleIntegrable hr.le
      (continuousOn_id.zpow₀ (u s) (fun z hz ↦ .inl (Annulus.on_nonzero hr hz)))).const_smul
  have he : finiteRow a B n m Y = ∑ s ∈ S, circleAverage (F s) 0 r := by
    refine sum_congr rfl fun s _ ↦ ?_
    unfold F
    rw [circleAverage_fun_smul,Annulus.mono]
    change (if u s = 0 then (torusPower Y (d s))⁻¹ else 0) = _
    split <;> simp
  rw [he,← circleAverage_fun_sum hc]
  apply circleAverage_congr_sphere
  intro z hz
  rw [abs_of_pos hr] at hz
  have hn := Annulus.on_nonzero hr hz
  simp only [mixedPartial_finite,Finset.prod_univ_sum,mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  change (torusPower Y (d s))⁻¹ • z ^ (m + ∑ j, d s j) =
    z^m * ∏ j, z ^ d s j / (Y.y j) ^ d s j
  rw [smul_eq_mul,zpow_add₀ hn,prod_div_distrib,power_sum hn]
  unfold torusPower
  ring

section
attribute [local instance] Contours.measurableDomain Contours.borelDomain
variable {α : Type} [Fintype α] [DecidableEq α]
    (C : α → ℤ) (B : Fin q → ℤ) (Y : Torus q) (ρ : α → ℝ)

def Separates : Prop :=
  ∀ i, 0 < ρ i ∧ ∀ g : Contours.Domain q, ∀ j : Fin q,
    if B j < C i then ‖(Contours.point g).y j‖ < ρ i else ρ i < ‖(Contours.point g).y j‖

def seriesMean (N : OnePoint ℕ) (w : Weight α q) : ℂ :=
  (∏ i, Real.circleAverage (fun z : ℂ ↦ z^(w.1 i) *
    ∏ j, mixedPartial N (C i) (B j) z (Y.y j)) 0 (ρ i)) * torusPower Y w.2

def seriesIntegral (N : OnePoint ℕ) : Formal α q →+ ℂ :=
  AddMonoidAlgebra.liftNC (AddMonoidHom.id ℂ) (fun w ↦ seriesMean C B Y ρ N w.toAdd)

def radii (i : α) := Annulus.radius (C i) B

omit [Fintype α] [DecidableEq α] in
theorem radii_separate (hB : Monotone B) : Separates C B (radii C B) :=
  fun i ↦ ⟨Annulus.positive (C i) B,Annulus.radii (C i) B hB⟩

omit [DecidableEq α] in
theorem seriesIntegral_eq (hB : Monotone B) (g : Contours.Domain q) (F : Formal α q) :
    seriesIntegral C B (Contours.point g) (radii C B) ∞ F = integrate C B (Contours.point g) F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,hx,hy,map_add]
  | single w k =>
    rw [seriesIntegral,integrate,AddMonoidAlgebra.liftNC_single,AddMonoidAlgebra.liftNC_single]
    change k * seriesMean C B (Contours.point g) (radii C B) ∞ w =
      k * upperMean C B (Contours.point g) w
    unfold seriesMean upperMean radii
    congr 2
    refine prod_congr rfl fun i _ ↦ ?_
    apply Real.circleAverage_congr_sphere
    intro z hz
    have hp := Annulus.positive (C i) B
    rw [abs_of_pos hp] at hz
    have he : ‖z‖ = Annulus.radius (C i) B := Annulus.norm_on hz
    dsimp only
    apply congrArg (_ * ·)
    refine prod_congr rfl fun j _ ↦ mixedSeries_eq ?_
    rw [he]
    exact Annulus.radii _ _ hB g j

/-- Apply the compact Levi pairing to the actual symmetric algebra
characters on arbitrary circles in the chamber of convergence. -/
def seriesPairing (N : OnePoint ℕ) (e : α ≃ Fin p) (u : α → ℤ) (E : Multiset ℤ) (F : Formal α q) :=
  ∫ g : Contours.Domain q,
    let Y := Contours.point g
    seriesIntegral C B Y ρ N (F * compact C B e * upperPart C e q true *
      (dualUpper e q (enum u) * upperPart C e q false)) *
      (lowerPart B Y true * (Contours.dualCharacter E Y * lowerPart B Y false)) ∂Contours.μ q

omit [DecidableEq α] in
theorem continuous_seriesMean (h : Separates C B ρ) (w : Weight α q) :
    Continuous fun a : OnePoint ℕ × Contours.Domain q ↦
      seriesMean C B (Contours.point a.2) ρ a.1 w := by
  unfold seriesMean
  refine Continuous.mul (continuous_finsetProd univ fun i _ ↦ ?_)
    ((Contours.monomial w.2).comp continuous_snd)
  simp only [Real.circleAverage_def]
  apply Continuous.const_smul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  let X := (OnePoint ℕ × Contours.Domain q) × ℝ
  let z (a : X) := circleMap 0 (ρ i) a.2
  have hz : Continuous z := (continuous_circleMap 0 _).comp continuous_snd
  have he (a : X) : ‖z a‖ = ρ i := (norm_circleMap_zero _ _).trans (abs_of_pos (h i).1)
  have hn (a : X) : z a ≠ 0 := norm_pos_iff.mp ((he a).symm ▸ (h i).1)
  refine Continuous.mul (hz.zpow₀ _ (fun a ↦ .inl (hn a))) ?_
  refine continuous_finsetProd univ fun j _ ↦ ?_
  let y (a : X) := (Contours.point a.1.2).y j
  have hy : Continuous y := (Contours.coordinate j).comp (continuous_snd.comp continuous_fst)
  have hny (a : X) : y a ≠ 0 := (Contours.point a.1.2).nz j
  let r : ℝ := (j.val+1 : ℕ)
  have hy' (a : X) : ‖y a‖ = r := by
    simp only [y,r,Contours.point,norm_mul,Complex.norm_natCast,Circle.norm_coe,mul_one]
  have h' := (h i).2 1 j
  have he' : ‖(Contours.point (1 : Contours.Domain q)).y j‖ = r := by
    simp only [Contours.point,r,norm_mul,Complex.norm_natCast,Circle.norm_coe,mul_one]
  rw [he'] at h'
  simp only [mixedPartial]
  by_cases hab : C i < B j
  · simp only [if_pos hab]
    rw [if_neg hab.not_gt] at h'
    exact continuous_partialSym (continuous_fst.comp continuous_fst) (hz.div hy hny)
      (fun a ↦ by rw [norm_div,he,hy']) ((div_lt_one ((h i).1.trans h')).mpr h')
  simp only [if_neg hab]
  by_cases hba : B j < C i
  · simp only [if_pos hba]
    rw [if_pos hba] at h'
    exact continuous_partialSym (continuous_fst.comp continuous_fst) (hy.div hz hn)
      (fun a ↦ by rw [norm_div,he,hy']) ((div_lt_one (h i).1).mpr h')
  simp only [if_neg hba]
  exact continuous_const

omit [DecidableEq α] in
theorem continuous_seriesIntegral (h : Separates C B ρ) (F : Formal α q) :
    Continuous fun a : OnePoint ℕ × Contours.Domain q ↦
      seriesIntegral C B (Contours.point a.2) ρ a.1 F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]; exact continuous_const
  | add x y hx hy => simp only [map_add]; exact hx.add hy
  | single w k =>
    simp only [seriesIntegral,AddMonoidAlgebra.liftNC_single]
    exact continuous_const.mul (continuous_seriesMean C B ρ h w)

omit [Fintype α] [DecidableEq α] in
theorem continuous_lowerPart (l : Bool) :
    Continuous (fun g : Contours.Domain q ↦ lowerPart B (Contours.point g) l) := by
  unfold lowerPart
  refine continuous_finsetProd _ fun i _ ↦ continuous_finsetProd _ fun j _ ↦ ?_
  exact continuous_const.sub ((Contours.coordinate i).div (Contours.coordinate j)
    fun g ↦ (Contours.point g).nz j)

/-- Passing from finite characters to the symmetric algebra under all
the compact integrals, with one common truncation for the root lines. -/
theorem seriesPairing_limit (h : Separates C B ρ) (e : α ≃ Fin p) (u : α → ℤ)
    (E : Multiset ℤ) (F : Formal α q) :
    Tendsto (fun n : ℕ ↦ seriesPairing C B ρ n e u E F) atTop
      (𝓝 (seriesPairing C B ρ ∞ e u E F)) := by
  apply (OnePoint.continuous_iff_from_nat (fun N ↦ seriesPairing C B ρ N e u E F)).mp
  unfold seriesPairing
  rw [← Measure.restrict_univ (μ := Contours.μ q)]
  apply continuous_parametric_integral_of_continuous _ isCompact_univ
  exact (continuous_seriesIntegral C B ρ h _).mul
    (((continuous_lowerPart B true).mul ((Contours.continuous_character E).mul
      (continuous_lowerPart B false))).comp continuous_snd)

/-- Formal coefficient extraction on the lower torus is characterized
on Laurent monomials. Only finite linear combinations occur below. -/
def Extracts (L : (Torus q → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ b, L (fun Y ↦ torusPower Y b) = if b = 0 then 1 else 0

theorem extracts_ct (q : ℕ) : Extracts (Contours.ct q) := by
  intro b
  split
  · subst b
    exact Contours.ct_zero
  exact Contours.ct_nonzero ‹_›

def finiteUpper (n : ℕ) : Formal α q →+ ℂ :=
  AddMonoidAlgebra.liftNC (AddMonoidHom.id ℂ) (fun w ↦
    (∏ i, finiteRow (C i) B n (w.toAdd.1 i) Y) * torusPower Y w.toAdd.2)

omit [DecidableEq α] in
theorem finiteUpper_eq (n : ℕ) (F : Formal α q) (h : ∀ i, 0 < ρ i) :
    finiteUpper C B Y n F = seriesIntegral C B Y ρ n F := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single w k =>
    rw [finiteUpper,seriesIntegral,AddMonoidAlgebra.liftNC_single,AddMonoidAlgebra.liftNC_single]
    unfold seriesMean
    congr 2
    exact prod_congr rfl fun i _ ↦ finiteRow_eq _ _ _ _ _ (h i)

def finitePairing (L : (Torus q → ℂ) →ₗ[ℂ] ℂ) (n : ℕ) (e : α ≃ Fin p)
    (u : α → ℤ) (E : Multiset ℤ) (F : Formal α q) :=
  L fun Y ↦ finiteUpper C B Y n (F * compact C B e * upperPart C e q true *
      (dualUpper e q (enum u) * upperPart C e q false)) *
      (lowerPart B Y true * (Contours.dualCharacter E Y * lowerPart B Y false))

theorem finitePairing_eq (h : Separates C B ρ) (n : ℕ) (e : α ≃ Fin p)
    (u : α → ℤ) (E : Multiset ℤ) (F : Formal α q) :
    finitePairing C B (Contours.ct q) n e u E F = seriesPairing C B ρ n e u E F := by
  unfold finitePairing seriesPairing
  simp only [finiteUpper_eq _ _ _ ρ n _ (fun i ↦ (h i).1)]
  apply Contours.ct_apply
  exact ((continuous_seriesIntegral C B ρ h _).comp
    (continuous_const.prodMk continuous_id)).mul
    ((continuous_lowerPart B true).mul ((Contours.continuous_character E).mul
      (continuous_lowerPart B false)))

theorem seriesPairing_eq (hB : Monotone B) (e : α ≃ Fin p) (u : α → ℤ)
    (E : Multiset ℤ) (F : Formal α q) :
    seriesPairing C B (radii C B) ∞ e u E F = compactIntegral C B e u E F := by
  unfold seriesPairing compactIntegral
  apply integral_congr_ae
  filter_upwards with g
  simp only [seriesIntegral_eq C B hB g]
end

/-- Finite compact Euler character formula. For each test the multiplicity
stabilizes once the cutoff in each root line is sufficiently large. -/
structure SeriesFormula (G : UnitaryPair p q) (V : EulerMap G) : Prop where
  dual : ∀ {α : Type} [Fintype α] [DecidableEq α]
    (e : α ≃ Fin p) (u : α → ℤ), decreasing e u → DualWeyl e q u
  compact : ∀ {J : Columns}, Signature J p q →
    ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (R : α ⊕ Fin q ≃ β) (v : β → Cell),
      enum (aboveSlots R v) = opens 0 J → enum (belowSlots R v) = closes 0 J →
      Monotone (belowSlots R v) → (enum v).Nodup →
      ∀ (e : α ≃ Fin p), (∀ i j, e i ≤ e j → aboveSlots R v i ≤ aboveSlots R v j) →
      ∃ (π : Perm β) (W : Multiset (Weight α q)),
        Weyl R v e π W ∧
        ∀ L : (Torus q → ℂ) →ₗ[ℂ] ℂ, Extracts L →
        ∀ u : α → ℤ, decreasing e u → ∀ E : Multiset ℤ, E.card = q →
          ∀ᶠ n : ℕ in atTop, finitePairing (aboveSlots R v) (belowSlots R v) L n e u E (character W) =
          (sizeWeyl J : ℂ) *
            (mult G (enum u) E (V (opens 0 J) (closes 0 J) (enum v)) : ℂ)

theorem SeriesFormula.trace {V : EulerMap G} (h : SeriesFormula G V) : TraceFormula G V := by
  refine ⟨h.dual,?_⟩
  intro J hs α β _ _ _ _ R v hu hd ha hn e he
  obtain ⟨π,W,hw,ht⟩ := h.compact hs R v hu hd ha hn e he
  refine ⟨π,W,hw,?_⟩
  intro u hm E hE
  rw [← seriesPairing_eq _ _ ha]
  exact tendsto_nhds_unique (seriesPairing_limit _ _ _ (radii_separate _ _ ha) e u E (character W))
    (tendsto_const_nhds.congr' (by
      filter_upwards [ht _ (extracts_ct q) u hm E hE] with n hn
      exact hn.symm.trans (finitePairing_eq _ _ _ (radii_separate _ _ ha) n e u E _)))

end Refine
end Upq.Aq.Pf

end
