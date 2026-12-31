import Upq.Aq.LineNumerator
import Upq.Aq.EulerDifferences
import Upq.Aq.InductionConjugacy

/-! # Finite-dimensional induction on the Levi character ring -/

noncomputable section
open ClassicalFPP Finset Equiv
open scoped Classical
namespace Upq.Aq.Pf.WeylTensor
variable {p q : ℕ} {G : UnitaryPair p q} {I J : Columns} {α β : Type}

namespace FiniteInduction

/-- Euler induction is independent of the coordinates and the choice of
a finite-dimensional module with the prescribed inducing character. -/
theorem invariant (h₁ : opens 0 I = opens 0 J) (h₂ : closes 0 I = closes 0 J)
    (P : Parabolic G I) (Q : Parabolic G J) (π : Perm (Fin (p+q)))
    (hs : ∀ i, (P.layout.block i).val = (Q.layout.block (π i)).val)
    (X : Representations.{0} P.pair) (Y : Representations.{0} Q.pair)
    (hx : FiniteDimensional ℂ X.V) (hy : FiniteDimensional ℂ Y.V)
    (he : inducing P (Equiv.refl _) X = inducing Q π Y)
    {A B} (ha : HasEuler P X A) (hb : HasEuler Q Y B) : A = B := by
  obtain ⟨d⟩ := Matching.exists_of_counts P Q h₁ h₂
  have ht : FiniteDimensional ℂ (d.transfer X).V := hx
  refine euler_congr Q (d.transfer X) Y ht hy ?_ (d.euler X ha) hb
  let σ : Perm (Fin (p+q)) := d.π.symm.trans π
  have hσ (i) : Q.layout.block (σ i) = Q.layout.block i := by
    apply Fin.ext
    change (Q.layout.block (π (d.π.symm i))).val = _
    rw [← hs,d.block,show Rows.reorder d.top d.bot = d.π from rfl,apply_symm_apply]
  have h := congrArg (rename d.π.symm) ((d.character X hx).trans he)
  rw [rename_inducing _ _ _ _ ht,rename_inducing _ _ _ _ hy,symm_trans_self] at h
  exact h.trans ((rename_inducing Q (Equiv.refl _) σ Y hy).symm.trans
    (invariant_inducing Q (Equiv.refl _) Y hy σ hσ))

theorem same (h₁ : opens 0 I = opens 0 J) (h₂ : closes 0 I = closes 0 J)
    (P : Parabolic G I) (Q : Parabolic G J) (e f : α ≃ Fin (p+q))
    (hs : ∀ i, (P.layout.block (e i)).val = (Q.layout.block (f i)).val)
    (X : Representations.{0} P.pair) (Y : Representations.{0} Q.pair)
    (hx : FiniteDimensional ℂ X.V) (hy : FiniteDimensional ℂ Y.V)
    (he : inducing P e X = inducing Q f Y)
    {A B} (ha : HasEuler P X A) (hb : HasEuler Q Y B) : A = B := by
  refine invariant h₁ h₂ P Q (e.symm.trans f) ?_ X Y hx hy ?_ ha hb
  · intro i
    simpa using hs (e.symm i)
  have h := congrArg (rename e.symm) he
  rwa [rename_inducing P e _ _ hx,rename_inducing Q f _ _ hy,Equiv.symm_trans_self] at h

/-- A regular array with the class of one finite-dimensional
representation realizing its Weyl numerator. -/
inductive Value (G : UnitaryPair p q) (U D : Multiset ℤ) (R : Multiset Cell)
    (A : Virtual G) : Prop where
  | of_character {I : Columns} (hu : opens 0 I = U) (hd : closes 0 I = D)
    {α : Type} [Fintype α] [DecidableEq α] (P : Parabolic G I) (e : α ≃ Fin (p+q))
    (c x : α → ℤ) (he : ∀ i, ((P.layout.block (e i)).val:ℤ) = c i)
    (hr : enum (fun i ↦ (c i,x i)) = R) (hx : chamber c x x)
    (Z : Representations.{0} P.pair) (hz : FiniteDimensional ℂ Z.V)
    (hn : shiftedCharacter P e c x Z = numerator c x) (ha : HasEuler P Z A)

theorem unique {U D R A B} (ha : Value G U D R A) (hb : Value G U D R B) : A = B := by
  cases ha with
  | @of_character I hU hD α _ _ P e c x he hr hx X hX hn ha =>
    cases hb with
    | @of_character J hV hB β _ _ Q f b y hf ht _ Y hY hm hb =>
      obtain ⟨π,hπ⟩ := enum_equiv (ht.trans hr.symm)
      have hc : c = b ∘ π := funext fun i ↦ congrArg Prod.fst (congrFun hπ i)
      have hy : x = y ∘ π := funext fun i ↦ congrArg Prod.snd (congrFun hπ i)
      have hk := reindex_shifted Q f Y hY π hm
      rw [← hc,← hy] at hk
      refine same (hU.trans hV.symm) (hD.trans hB.symm) P Q e (π.trans f) ?_
        X Y hX hY (mul_right_cancel₀ (denominator_ne_zero hx) (hn.trans hk.symm)) ha hb
      intro i
      exact Nat.cast_injective (R := ℤ)
        ((he i).trans ((congrFun hc i).trans (hf (π i)).symm))

def classes (G : UnitaryPair p q) : EulerMap G :=
  fun U D R ↦ if h : ∃ A, Value G U D R A then h.choose else 0

theorem of_character [Fintype α] [DecidableEq α]
    (P : Parabolic G I) (e : α ≃ Fin (p+q)) (c x : α → ℤ)
    (he : ∀ i, ((P.layout.block (e i)).val : ℤ) = c i)
    (hx : chamber c x x) (Z : Representations.{0} P.pair) (hz : FiniteDimensional ℂ Z.V)
    (hn : shiftedCharacter P e c x Z = numerator c x) :
    HasEuler P Z (classes G (opens 0 I) (closes 0 I) (enum fun i ↦ (c i,x i))) := by
  obtain ⟨A,ha⟩ := finite_euler P Z hz
  have hv : Value G (opens 0 I) (closes 0 I) (enum fun i ↦ (c i,x i)) A :=
    .of_character rfl rfl P e c x he rfl hx Z hz hn ha
  have h := Exists.intro A hv
  rw [classes,dif_pos h,unique h.choose_spec hv]
  exact ha

end FiniteInduction
end Upq.Aq.Pf.WeylTensor
end
