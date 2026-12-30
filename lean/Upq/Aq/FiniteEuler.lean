import Upq.Aq.WeylRefinement

/-! # Upper Weyl alternation against a linear functional in the lower variables -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf.Refine

section
variable {p q : ℕ} {G : UnitaryPair p q}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable (P : Laurent q) (C : α → ℤ) (B : Fin q → ℤ)
  (Y : Torus q) (b : α → ℤ)

section
variable (R : α ⊕ Fin q ≃ β) (v : β → Cell) (e : α ≃ Fin p)
local notation "U" => aboveSlots R v
local notation "D" => belowSlots R v
variable (ℓ : (Torus q → ℂ) →ₗ[ℂ] ℂ)

def evaluate (F : Formal α q) :=
  ∑ τ : Perm α, ε τ * ℓ (fun Y ↦ coefficient P C B Y (b ∘ τ) ∅ F)

def slotTerm (π : Perm β) (τ : Perm α) (Y : Torus q) :=
  Contours.numerator U D
    (fun i ↦ (v (π (R (.inl i)))).2) (fun j ↦ (v (π (R (.inr j)))).2) P (b ∘ τ) Y

def test :=
  ∑ σ : Perm β, if preserves v σ then
    ε σ * ∑ τ : Perm α, ε τ * ℓ (slotTerm P b R v σ τ) else 0

theorem evaluate_refined {π : Perm β} {W : Multiset (Weight α q)}
    (h : Weyl R v e π W) :
    evaluate P U D b ℓ (shifted U D e W) = ε π * test P b R v ℓ := by
  have he (τ : Perm α) :
      (fun Y ↦ coefficient P U D Y (b ∘ τ) ∅ (shifted U D e W)) =
      ε π • ∑ σ : Perm β, if preserves v σ then ε σ • slotTerm P b R v σ τ else 0 := by
    funext Y
    rw [refined P Y (b ∘ τ) R v e h,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    congr 1
    apply sum_congr rfl
    intro σ _
    split <;> rfl
  simp only [evaluate,test,he,map_smul,map_sum,smul_eq_mul,mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro σ _
  by_cases hc : preserves v σ
  · simp only [if_pos hc,mul_sum,map_smul,smul_eq_mul]
    apply sum_congr rfl
    intro τ _
    ring
  simp [hc]

theorem evaluate_perm (ρ : Perm α) (F : Formal α q) :
    evaluate P C B (b ∘ ρ) ℓ F = ε ρ * evaluate P C B b ℓ F := by
  rw [evaluate,evaluate,mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft ρ) _ _ fun τ ↦ ?_
  rw [Equiv.coe_mulLeft,ε_mul,← mul_assoc,← mul_assoc,ε_sq,one_mul]
  rfl

section
/-! ## A change of order of the tested upper weight -/

def shiftedTarget (u : α → ℤ) (i : α) := u i + p - 1 - (e i).val

def decreasing (u : α → ℤ) : Prop := ∀ i j, e i ≤ e j → u j ≤ u i

omit [DecidableEq α] in
theorem sort_target {L : Multiset ℤ} (ht : ShiftedTarget p L b) :
    ∃ (u : α → ℤ) (τ : Perm α), enum u = L ∧ decreasing e u ∧ b = shiftedTarget e u ∘ τ := by
  obtain ⟨u,f,rfl,he,hb⟩ := ht
  let τ := f.trans e.symm
  refine ⟨u ∘ τ.symm,τ,enum_comp _ _,?_,?_⟩
  · intro i j hij
    apply he
    simpa only [τ,Equiv.symm_trans_apply,symm_symm,apply_symm_apply] using hij
  funext i
  simp [shiftedTarget,τ,hb]

variable {L : Multiset ℤ} {π : Perm β} {W : Multiset (Weight α q)}

theorem normalized (h : Weyl R v e π W) (τ : Perm α) (u : α → ℤ) :
    test P (shiftedTarget e u ∘ τ) R v ℓ =
      ε π * ε τ * evaluate P U D (shiftedTarget e u) ℓ (shifted U D e W) := by
  rw [mul_assoc,← evaluate_perm, evaluate_refined P _ R v e ℓ h,← mul_assoc,ε_sq,one_mul]
end
end

section
/-! ## Compact Euler induction with the finite-dimensional character left intact -/

abbrev Test (q : ℕ) := Multiset ℤ → ((Torus q → ℂ) →ₗ[ℂ] ℂ)
abbrev Multiplicities (G : UnitaryPair p q) :=
  Multiset ℤ → Multiset ℤ → (Virtual G →ₗ[ℤ] ℤ)

/-- Ordinary finite-dimensional Weyl formula and compact Euler pairing
in the orders of the two rows. The final sign comes from the convention
for the dual compact denominator. -/
def Formula (G : UnitaryPair p q) (P : Laurent q) (H : Test q) (m : Multiplicities G)
    (V : EulerMap G) : Prop :=
  ∀ {J : Columns}, Signature J p q →
    ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (R : α ⊕ Fin q ≃ β) (v : β → Cell),
      enum (aboveSlots R v) = opens 0 J → enum (belowSlots R v) = closes 0 J →
      Monotone (belowSlots R v) → (enum v).Nodup →
      ∃ (e : α ≃ Fin p) (π : Perm β) (W : Multiset (Weight α q)),
        (∀ i j, e i ≤ e j → aboveSlots R v i ≤ aboveSlots R v j) ∧
        Weyl R v e π W ∧
        ∀ u : α → ℤ, decreasing e u → ∀ E : Multiset ℤ, E.card = q →
          evaluate P (aboveSlots R v) (belowSlots R v) (shiftedTarget e u) (H E)
            (shifted (aboveSlots R v) (belowSlots R v) e W) =
          ε (Fin.revPerm (n := q)) * (sizeWeyl J : ℂ) *
            (m (enum u) E (V (opens 0 J) (closes 0 J) (enum v)) : ℂ)

variable (R : α ⊕ Fin q ≃ β) (v : β → Cell)
variable {P : Laurent q} {V : EulerMap G} {H : Test q} {m : Multiplicities G}

theorem Formula.refine (h : Formula G P H m V)
    {J : Columns} (hs : Signature J p q)
    (hu : enum (aboveSlots R v) = opens 0 J) (hd : enum (belowSlots R v) = closes 0 J)
    (ha : Monotone (belowSlots R v)) (hn : (enum v).Nodup)
    {L : Multiset ℤ} (ht : ShiftedTarget p L b) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∀ E : Multiset ℤ, E.card = q →
      test P b R v (H E) = s * (sizeWeyl J : ℂ) *
        (m L E (V (opens 0 J) (closes 0 J) (enum v)) : ℂ) := by
  obtain ⟨e,π,W,_,hw,he⟩ := h hs R v hu hd ha hn
  obtain ⟨u,τ,rfl,hs',rfl⟩ := sort_target b e ht
  refine ⟨ε π * ε τ * ε (Fin.revPerm (n := q)),?_,fun E hE ↦ ?_⟩
  · rcases ε_cases π with hp|hp <;> rcases ε_cases τ with ht|ht <;>
      rcases ε_cases (Fin.revPerm (n := q)) with hq|hq <;> simp [hp,ht,hq]
  rw [normalized P R v e (H E) hw,he u hs' E hE]
  ring
end
end

section
/-! ## Specialization to the compact character pairing -/

variable {p q : ℕ} {G : UnitaryPair p q}

def CompactEuler (G : UnitaryPair p q) (V : EulerMap G) : Prop :=
  Formula G (Laurent.coefficients q) (fun E ↦ Contours.pairWith E q) (mult G) V

theorem euler {V : EulerMap G} (h : CompactEuler G V) : Contours.Euler G V := by
  intro J hs α β _ _ _ _ R v hu hd ha hn L b ht
  obtain ⟨s,hsgn,he⟩ := Formula.refine b R v h hs hu hd ha hn ht
  refine ⟨s,hsgn,fun E hE ↦ ?_⟩
  rw [← he E hE,test]
  apply sum_congr rfl
  intro σ _
  split
  · congr 1
    apply sum_congr rfl
    intro τ _
    rw [← Contours.integral_eq]
    rfl
  rfl
end

end Upq.Aq.Pf.Refine

end
