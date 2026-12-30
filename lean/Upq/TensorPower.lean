import Upq.AuxiliaryTensorMap

/-! # The tensor powers of the defining representation -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n d : ℕ} (L : Space n)

abbrev power (L : Space n) : ℕ → Space n
  | 0 => L
  | d+1 => (L.power d).defining

theorem Rational.power {L : Space n} (h : L.Rational) (d : ℕ) : (L.power d).Rational := by
  induction d with
  | zero => exact h
  | succ d ih => exact ih.defining

abbrev Indices (d n : ℕ) := Fin d → Fin n

def entry : {d : ℕ} → Indices d n → (L.power d).V →ₗ[ℂ] L.V
  | 0, _ => LinearMap.id
  | d+1, a => (entry (Fin.tail a)) ∘ₗ (L.power d).component (a 0)

def fill {W : Type} [AddCommGroup W] [Module ℂ W] :
    {d : ℕ} → (Indices d n → W →ₗ[ℂ] L.V) → W →ₗ[ℂ] (L.power d).V
  | 0,f => f Fin.elim0
  | d+1,f => (L.power d).assemble fun i ↦ fill (fun a ↦ f (Fin.cons i a))

theorem entry_next (a : Indices (d+1) n) (x : (L.power (d+1)).V) :
    L.entry a x = L.entry (Fin.tail a) ((L.power d).component (a 0) x) := rfl

theorem entry_cons (i : Fin n) (a : Indices d n) (x : (L.power (d+1)).V) :
    L.entry (Fin.cons i a) x = L.entry a ((L.power d).component i x) := by
  rw [entry_next,Fin.cons_zero,Fin.tail_cons]

theorem entry_fill {W : Type} [AddCommGroup W] [Module ℂ W]
    (f : Indices d n → W →ₗ[ℂ] L.V) (x : W) (a : Indices d n) :
    L.entry a (L.fill f x) = f a x := by
  induction d with
  | zero =>
    have he : a = Fin.elim0 := Subsingleton.elim _ _
    rw [he]
    rfl
  | succ d ih =>
    rw [entry_next,fill,assemble_apply,ih,Fin.cons_self_tail]

theorem entries_ext {x y : (L.power d).V}
    (h : ∀ a, L.entry a x = L.entry a y) : x = y := by
  induction d with
  | zero => exact h Fin.elim0
  | succ d ih =>
    apply (L.power d).bundle_ext
    intro i
    apply ih
    intro a
    rw [← entry_cons,← entry_cons,h]

end Upq.Angular.Space
