import Upq.Aq.WeylTransport
import Upq.Aq.LeviPlaces

/-! # Weyl alternation over one Levi factor at a time -/

noncomputable section
open Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf.WeylTensor
open Angular
variable {α : Type} {m n : ℕ} {b : α → Fin m} {k : Fin m}
  {r x : α → ℤ} {V : Space n} {S : Finset (Weight n)} {μ : Weight n}

namespace Block
variable (s : Slots b k n)

abbrev extend (τ : Perm (Fin n)) := τ.extendDomain s

theorem fixes (τ : Perm (Fin n)) (i : α) : b (extend s τ i) = b i := by
  by_cases h : b i = k
  · rw [extend,Perm.extendDomain_apply_subtype τ s h,(s _).property,h]
  rw [extend,Perm.extendDomain_apply_not_subtype τ s h]

theorem preserves {σ : Perm α} (hσ : ∀ i, b (σ i) = b i) :
    ∃ π : Perm (Fin n), ∀ i, σ (s i) = s (π i) := by
  let e : {i // b i = k} ≃ {i // b i = k} :=
    σ.subtypeEquiv (fun _ ↦ by rw [hσ])
  exact ⟨(s.trans e).trans s.symm,fun i ↦ by
    change σ (s i) = (s (s.symm (e (s i)))).val
    rw [s.apply_symm_apply]; rfl⟩

theorem invariant (hV : V.Rational) (hs : ∀ a, a ∈ S ↔ CompactCharacter.degree V a ≠ 0)
    {σ : Perm α} (hσ : ∀ i, b (σ i) = b i) :
    weightSum V S (insertWeight s) = weightSum V S (fun a ↦ insertWeight s a ∘ σ) := by
  obtain ⟨π,hπ⟩ := preserves s hσ
  have he (a : Weight n) (τ : Perm (Fin n)) : a ∘ τ ∈ S ↔ a ∈ S := by
    rw [hs,hs,CompactCharacter.rearrange hV (enum_comp τ a)]
  refine sum_bij' (fun a _ ↦ a ∘ π.symm) (fun a _ ↦ a ∘ π)
    (fun a ha ↦ (he a _).mpr ha) (fun a ha ↦ (he a _).mpr ha)
    (fun a _ ↦ by simp [Function.comp_assoc]) (fun a _ ↦ by simp [Function.comp_assoc]) ?_
  intro a _
  have hw : insertWeight s (a ∘ π.symm) ∘ σ = insertWeight s a := by
    funext i
    by_cases h : b i = k
    · obtain ⟨j,hj⟩ := s.surjective ⟨i,h⟩
      have hi : (s j).val = i := congrArg Subtype.val hj
      rw [← hi,Function.comp_apply,hπ,insertWeight_apply,insertWeight_apply,
        Function.comp_apply,π.symm_apply_apply]
    simp [insertWeight,h,hσ]
  have hd := CompactCharacter.rearrange hV (enum_comp π.symm a)
  simp only [CompactCharacter.degree,Nat.cast_inj] at hd
  simp only [hw,hd]

variable [Fintype α] [DecidableEq α]

def partialSum (x : α → ℤ) (σ : Perm α) :=
  alternatingSum (fun τ : Perm (Fin n) ↦ x ∘ (extend s τ * σ))

theorem average (x : α → ℤ) :
    (∑ σ : Perm α, if ∀ i, b (σ i) = b i then (σ.sign:ℤ) • partialSum s x σ else 0) =
    Fintype.card (Perm (Fin n)) • numerator (labels b) x := by
  rw [← sum_filter]
  simp only [partialSum,alternatingSum,Finset.smul_sum]
  rw [sum_comm]
  have h (τ : Perm (Fin n)) :
      (∑ σ ∈ univ.filter (fun σ : Perm α ↦ ∀ i, b (σ i) = b i),
        (σ.sign:ℤ) • AddMonoidAlgebra.single (x ∘ (extend s τ * σ)) (τ.sign:ℤ)) =
        numerator (labels b) x := by
    rw [sum_filter,numerator]
    apply Fintype.sum_equiv (Equiv.mulLeft (extend s τ))
    intro σ
    have he : (∀ i, labels b ((extend s τ * σ) i) = labels b i) ↔ ∀ i, b (σ i) = b i := by
      simp only [labels,Perm.mul_apply,fixes,Nat.cast_inj,Fin.val_inj]
    simp only [Equiv.coe_mulLeft,he]
    split
    · rw [map_mul,Units.val_mul,extend,Perm.sign_extendDomain,AddMonoidAlgebra.smul_single,
        smul_eq_mul,mul_comm]
    rfl
  simp only [h,sum_const,card_univ]


omit [Fintype α] [DecidableEq α] in
private theorem translate_slot (τ : Perm (Fin n)) (t : ℤ)
    (hx : ∀ i : Fin n, x (s i) = t - i.val) (a : Weight n) :
    (x + insertWeight s a) ∘ extend s τ =
    x + insertWeight s (a ∘ τ + CompactCharacter.shift τ) := by
  funext i
  by_cases h : b i = k
  · obtain ⟨j,hj⟩ := s.surjective ⟨i,h⟩
    have hi : (s j).val = i := congrArg Subtype.val hj
    rw [← hi,Function.comp_apply,extend,Perm.extendDomain_apply_image]
    simp only [Pi.add_apply,insertWeight_apply,hx,CompactCharacter.shift,Pi.sub_apply,
      Function.comp_apply,CompactCharacter.positions]
    ring
  simp [extend,Perm.extendDomain_apply_not_subtype _ s h,insertWeight,h]

omit [Fintype α] [DecidableEq α] in
theorem product_slot (hV : V.Simple μ) (hs : ∀ a, a ∈ S ↔ CompactCharacter.degree V a ≠ 0)
    (t : ℤ) (hx : ∀ i : Fin n, x (s i) = t - i.val)
    {σ : Perm α} (hσ : ∀ i, b (σ i) = b i) :
    weightSum V S (insertWeight s) * partialSum s x σ =
    partialSum s (x + insertWeight s μ) σ := by
  rw [invariant s hV.rational hs hσ]
  refine weyl_transport hV (fun a ↦ (hs a).mpr) _ _ _ (fun a ↦ (x + insertWeight s a) ∘ σ) ?_ ?_
  · intro a τ
    have hp := translate_slot s τ t hx 0
    have hz : insertWeight s 0 = 0 := by ext i; simp [insertWeight]
    rw [hz,add_zero,Pi.zero_comp,zero_add] at hp
    funext i
    change insertWeight s a (σ i) + (x ∘ extend s τ) (σ i) = _
    rw [hp]
    by_cases h : b (σ i) = k <;> simp [insertWeight,h]
    ring
  intro τ
  exact congrArg (fun y ↦ y ∘ σ) (translate_slot s τ t hx μ).symm

/-- Replace the Weyl denominator on a single block by the numerator
of the simple representation on that block. -/
theorem multiply (hV : V.Simple μ) (hs : ∀ a, a ∈ S ↔ CompactCharacter.degree V a ≠ 0)
    (t : ℤ) (hx : ∀ i : Fin n, x (s i) = t - i.val) :
    weightSum V S (insertWeight s) * numerator (labels b) x =
    numerator (labels b) (x + insertWeight s μ) := by
  let N := Fintype.card (Perm (Fin n))
  have hn : 0 < N := Fintype.card_pos
  suffices N • (weightSum V S (insertWeight s) * numerator (labels b) x) =
      N • numerator (labels b) (x + insertWeight s μ) by
    ext i
    have he := congrArg (fun t ↦ t.coeff i) this
    simp only [AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply] at he
    simp only [nsmul_eq_mul] at he
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') he
  rw [← mul_smul_comm,← average s,← average s,mul_sum]
  apply sum_congr rfl
  intro σ _
  split
  · next h => rw [mul_smul_comm,product_slot s hV hs t hx h]
  rw [mul_zero]

end Block
end Upq.Aq.Pf.WeylTensor
end
