import Upq.InvariantRows

/-! # The implication of Corollary 4.3 needed in Section 20

The two hypotheses in the final lemma of this file are internal assertions.
They isolate the uses of Lemma 2.2 and Proposition 3.1 respectively. -/

noncomputable section
open ClassicalFPP Finset
namespace Upq.Datum

/-- The choice of the first constant segment made using Lemma 2.2. -/
def SegmentChoice : Prop :=
  ∀ D : Datum, (∃ a : ℤ, TopConstant D.τ.val a) ∨
    ∃ C : Segment D.τ.val, D.Cut (initial D.p D.q C.k.val C.t)

/-- The part of Proposition 3.1 which is used to exclude a negative square.
The ranks may depend on the chosen type μ. -/
def LiftNegative : Prop :=
  ∀ (D : Datum) (μ : D.Weight), D.Bad μ →
    ∀ (S : Finset (Index D.p D.q)) (a b : ℤ), D.Cut S → Separates D.τ.val S a b →
      ∃ Y : Datum, D.p + D.q ≤ Y.p ∧ D.p + D.q ≤ Y.q ∧ (Y.p : ℤ) - Y.q = a - b ∧
        Y.τ.val = phi Y.p Y.q a b D.τ.val ∧ Y.Bad (liftType Y.p Y.q a b μ)

open InvariantRows

theorem reduce_constant (lift : LiftNegative) (D : Datum) (μ : D.Weight) (bad : D.Bad μ)
    (a : ℤ) (ht : TopConstant D.τ.val a) : Reduced := by
  obtain ⟨B, hB, hd, hτ, hμ⟩ := choose_first a D.τ.val μ.val
  obtain ⟨Y, _, _, hY, hYτ, ybad⟩ :=
    lift D μ bad univ a (a-B) D.cut_univ (first_cut ht hτ)
  let ν := liftType Y.p Y.q a (a-B) μ
  have hYd : (Y.p : ℤ) - Y.q = B := by omega
  have hY₀ : TopConstant Y.τ.val 0 := by rw [hYτ]; exact first_zero _ _ ht hτ
  have hY₁ : SecondBounds B Y.τ.val := by rw [hYτ]; exact first_lift _ _ hd hτ
  have hν : SecondBounds B ν.val := first_lift _ _ hd hμ
  obtain ⟨C, hC, hu, hu'⟩ := choose_second Y.τ.val ν.val
  obtain ⟨T, _, _, hT, hTτ, tbad⟩ :=
    lift Y ν ybad ∅ 0 C Y.cut_empty (second_cut hY₀ hu)
  let ξ := liftType T.p T.q 0 C ν
  have hTd : (T.p : ℤ) - T.q = -C := by omega
  have hT₁ : ThirdBounds B C T.τ.val := by
    rw [hTτ]
    exact second_lift _ _ hYd hB hC hY₁ hu
  have hξ : ThirdBounds B C ξ.val := second_lift _ _ hYd hB hC hν hu'
  obtain ⟨Z, _, _, hZ, hZτ, zbad⟩ := lift T ξ tbad ∅ C (-B) T.cut_empty (third_cut hT₁)
  obtain ⟨h₁, h₂, h₃⟩ := third_lift hTd hZ hB hC hT₁
  rw [← hZτ] at h₁ h₃
  have hfix := (third_lift hTd hZ hB hC hξ).1
  refine ⟨Z, ⟨?_, h₂, h₃⟩, liftType Z.p Z.q C (-B) ξ, ?_,
    Z.compactTests_of_first zbad.1, zbad.2⟩
  · intro i
    simpa only [Int.cast_zero] using h₁ i
  · intro i
    simpa only [liftType, Int.cast_zero] using hfix i

/-- Descent works with any successive choices allowed by Lemma 2.2.
The integer m is attached to a choice, so no uniqueness of the block
decomposition has to be imposed on the module. -/
theorem reduction_from_lifts (choice : SegmentChoice) (lift : LiftNegative)
    (D : Datum) (μ : D.Weight) (bad : D.Bad μ) : Reduced := by
  let P := fun n : ℕ ↦ ∃ (X : Datum) (ν₀ : X.Weight) (A : Segment X.τ.val),
    X.Bad ν₀ ∧ X.Cut (initial X.p X.q A.k.val A.t) ∧ A.size = n
  rcases choice D with ⟨a, ha⟩ | ⟨C, hC⟩
  · exact reduce_constant lift D μ bad a ha
  have hex : ∃ n, P n := ⟨C.size, D, μ, C, bad, hC, rfl⟩
  classical
  obtain ⟨X, ξ, A, hneg, hcut, he⟩ := Nat.find_spec hex
  obtain ⟨Y, hr, hs, hrs, hy, hbad⟩ :=
    lift X ξ hneg _ A.a A.b hcut A.separates
  rcases choice Y with ⟨a, ha⟩ | ⟨B, hB⟩
  · exact reduce_constant lift Y _ hbad a ha
  have hm := Nat.find_min' hex (m := B.size) ⟨Y, _, B, hbad, hB, rfl⟩
  have hlt : B.size < A.size := by
    have hd (ν : UnitaryWeight Y.p Y.q) (h : ν = phi Y.p Y.q A.a A.b X.τ.val)
        (T : Segment ν) : T.size < A.size := by
      subst ν
      exact A.decrease hr hs hrs T
    exact hd Y.τ.val hy B
  exact False.elim ((hlt.trans_eq he).not_ge hm)

end Upq.Datum
