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

end Refine
end Upq.Aq.Pf

end
