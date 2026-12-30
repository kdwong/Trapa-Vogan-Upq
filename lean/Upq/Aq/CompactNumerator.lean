import Upq.Aq.CompactIntegration
import Upq.Aq.CompactFormula
import Upq.Aq.LaurentCoefficients
import Upq.Aq.SelectExterior

/-! # Regularity on the product of lower circles -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
namespace Upq.Aq.Pf
open Angular
open scoped Classical
variable {p q n : ℕ} {L E : Multiset ℤ}
open MeasureTheory TopologicalSpace
namespace Contours
attribute [local instance] measurableDomain borelDomain
variable {α β : Type} {I : Columns} {G : UnitaryPair p q}

theorem monomial_ne (Y : Torus q) (b : Fin q → ℤ) : torusPower Y b ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ (Y.nz i)

theorem continuous_character (L : Multiset ℤ) :
    Continuous (fun g : Domain q ↦ dualCharacter L (point g)) := by
  unfold dualCharacter
  exact continuous_finsetSum _ fun b _ ↦ continuous_const.div (monomial b)
    fun _ ↦ monomial_ne _ _

theorem continuous_denominator :
    Continuous (fun g : Domain q ↦ denominator (point g)) := by
  unfold denominator
  refine continuous_finsetProd _ fun i _ ↦ continuous_finsetProd _ fun j _ ↦ ?_
  exact (continuous_const.sub ((coordinate i).div (coordinate j) (fun g ↦
    (point g).nz _))).div (coordinate i).neg (fun g ↦ neg_ne_zero.mpr ((point g).nz _))

theorem continuous_divisor (i : Fin q) :
    Continuous (fun g : Domain q ↦ divisor (point g).y i) :=
  continuous_finsetProd _ fun j _ ↦ continuous_const.sub
    ((coordinate i).div (coordinate j) (fun g ↦ (point g).nz _))

theorem continuous_row (P : Laurent q) (B : Fin q → Prop) (d : ℤ) :
    Continuous (fun g : Domain q ↦ P.row (point g) B d) := by
  by_cases hq : 0 < q
  · simp only [P.coeff _ hq]
    refine continuous_finsetSum _ fun i _ ↦ Continuous.mul ?_ ?_
    · exact (continuous_divisor i).inv₀ (fun g ↦ divisor_ne (point g).nz (point g).distinct i)
    have ht : Continuous (fun g : Domain q ↦ (point g).y i ^ (-d)) :=
      (coordinate i).zpow₀ _ fun g ↦ .inl ((point g).nz _)
    split_ifs <;> exact Continuous.sub (by first | exact ht | exact continuous_const)
      (by first | exact ht | exact continuous_const)
  obtain rfl : q = 0 := by omega
  simp [Laurent.row,P.one,continuous_const]

theorem continuous_entry (P : Laurent q) (a : ℤ) (B : Fin q → ℤ) (t b : ℤ) :
    Continuous (fun g : Domain q ↦ P.take (point g) (fun j ↦ B j < a) b
      (RatFunc.X ^ t * ∏ j, rootFactor a (B j) ((point g).y j))) := by
  simp only [rowProduct,map_smul,smul_eq_mul,P.shift]
  refine Continuous.mul ?_ (continuous_row P _ _)
  exact continuous_finsetProd _ fun i _ ↦ continuous_const.mul
    ((coordinate i).zpow₀ _ fun g ↦ .inl ((point g).nz _))

/-! ## The alternating sum in the upper compact Weyl formula -/

section
variable [Fintype α]
variable (C : α → ℤ) (B : Fin q → ℤ) (u : α → ℤ) (v : Fin q → ℤ)

/-- The contribution of a weight in the finite Levi Weyl numerator,
before summing over either the upper or the Levi Weyl group. -/
def numerator (P : Laurent q) (b : α → ℤ) (Y : Torus q) : ℂ :=
  (∏ i, P.take Y (fun j ↦ B j < C i) (b i)
    (RatFunc.X ^ (u i - q + (univ.filter fun j ↦ B j < C i).card : ℤ) *
      ∏ j, rootFactor (C i) (B j) (Y.y j))) *
    torusPower Y (fun j ↦ v j - Fintype.card α + (univ.filter fun i ↦ C i ≤ B j).card)

theorem continuous_numerator (P : Laurent q) (b : α → ℤ) :
    Continuous (fun g ↦ numerator C B u v P b (point g)) :=
  (continuous_finsetProd _ fun _ _ ↦ continuous_entry P _ _ _ _).mul (monomial _)

/-- Normalized integration of the lower character against a numerator. -/
def integral (P : Laurent q) (b : α → ℤ) (E : Multiset ℤ) : ℂ :=
  ∫ g : Domain q, numerator C B u v P b (point g) *
    (denominator (point g) * dualCharacter E (point g)) ∂μ q

theorem integral_eq (P : Laurent q) (b : α → ℤ) (E : Multiset ℤ) :
    pairWith E q (numerator C B u v P b) = integral C B u v P b E :=
  ct_apply (f := fun Y ↦ numerator C B u v P b Y * (denominator Y * dualCharacter E Y))
    ((continuous_numerator _ _ _ _ _ _).mul (continuous_denominator.mul (continuous_character _)))

variable [DecidableEq α]

theorem alternation (P : Laurent q) (d : α → ℕ) (b : α → ℤ) :
    (fun Y ↦ rawTerm P Y C B u v d b) =
      ∑ τ : Perm α, ε τ • numerator C B u v P (b ∘ τ) := by
  funext Y
  rw [rawTerm,← Matrix.det_transpose,Matrix.det_apply',sum_mul,Finset.sum_apply]
  apply sum_congr rfl
  intro τ _
  have hl : lowerBase C B v = fun j ↦ v j - Fintype.card α +
      (univ.filter fun i ↦ C i ≤ B j).card := funext fun _ ↦ base_eq ..
  simp only [Matrix.transpose_apply,rawMatrix,Matrix.of_apply,numerator,upperBase,hl,
    Pi.smul_apply,smul_eq_mul,Function.comp_apply,base_eq,ε,mul_assoc]

theorem alternating_integral (P : Laurent q) (d : α → ℕ) (b : α → ℤ) (E : Multiset ℤ) :
    (weyl q).take E (fun Y ↦ rawTerm P Y C B u v d b) =
      ∑ τ : Perm α, ε τ * integral C B u v P (b ∘ τ) E := by
  rw [alternation,map_sum]
  exact sum_congr rfl fun τ _ ↦ by rw [map_smul,smul_eq_mul,weyl,integral_eq]

end

/-! ## Compact Euler induction for arbitrary finite-dimensional Levi input -/

/-- Integrated compact Weyl formula for the centered Euler characteristic.
The labels within each Levi factor may be any distinct integers. Their
order contributes an overall sign. The sign also incorporates the
ordering of the upper target and the lower Weyl denominator. -/
def Euler (G : UnitaryPair p q) (V : EulerMap G) : Prop :=
  ∀ {J : Columns}, Signature J p q →
    ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (R : α ⊕ Fin q ≃ β) (v : β → Cell),
      enum (aboveSlots R v) = opens 0 J → enum (belowSlots R v) = closes 0 J →
      Monotone (belowSlots R v) → (enum v).Nodup →
      ∀ (L : Multiset ℤ) (b : α → ℤ), ShiftedTarget p L b →
        ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∀ E : Multiset ℤ, E.card = q →
          (∑ σ : Perm β, if preserves v σ then ε σ * ∑ τ : Perm α, ε τ *
            integral (aboveSlots R v) (belowSlots R v)
              (fun i ↦ (v (σ (R (.inl i)))).2) (fun j ↦ (v (σ (R (.inr j)))).2)
              (Laurent.coefficients q) (b ∘ τ) E else 0) =
            s * (sizeWeyl J : ℂ) * (mult G L E (V (opens 0 J) (closes 0 J) (enum v)) : ℂ)

theorem regularize {f : ℤ → ℤ} (k : ℤ) (hf : Inflation f) : Function.Injective (translateCell k f) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  simp only [translateCell,Prod.mk.injEq,add_left_inj,hf.strict.injective.eq_iff] at he
  exact Prod.ext he.1 he.2

theorem torus_formula {V : EulerMap G} (h : Euler G V) :
    TorusFormula G (Laurent.coefficients q) (weyl q) (deform V) := by
  intro J k f hs hf α β _ _ _ _ R v hv d L b ht
  let w := translateCell k f ∘ v
  have hw : enum w = (cells 0 J).map (translateCell k f) := by
    rw [← hv.full,enum_map]
  have hn : (enum w).Nodup := by
    rw [hw,Multiset.nodup_map_iff_of_injective (regularize k hf)]
    exact cells_nodup _ _
  obtain ⟨s,hs,h⟩ := h hs R w hv.heads hv.feet hv.sorted hn L b ht
  refine ⟨s,hs,fun E hE ↦ ?_⟩
  have eq := h E hE
  rw [hw] at eq
  refine Eq.trans ?_ eq
  apply sum_congr rfl
  intro σ _
  by_cases ho : preserves v σ
  · rw [if_pos ho,if_pos (show preserves w σ from ho)]
    unfold leviTerm
    rw [alternating_integral]
    rfl
  rw [if_neg ho,if_neg (show ¬preserves w σ from ho)]

end Contours
end Upq.Aq.Pf

end
