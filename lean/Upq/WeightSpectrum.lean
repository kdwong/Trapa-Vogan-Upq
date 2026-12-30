import Upq.RootEigenvalue
import Mathlib.Tactic.IntervalCases

/-! # Expansion of a weight vector into compact root strings -/

noncomputable section
open LinearMap
namespace Upq.Angular.Space
variable {n : ℕ} {L : Space n} {γ : Weight n} {i j : Fin n} {x : L.V}

def String (L : Space n) (γ : Weight n) (i j : Fin n) (l : ℕ) (v : L.V) :=
  v ∈ L.weight γ ∧ L.casimir γ i j v = (level (diff γ i j) l : ℂ) • v

theorem String.exchange {l : ℕ} (h : L.String γ i j l x) (t : ℝ) :
    L.exchange γ i j t x = (scalar (diff γ i j) l t : ℂ) • x :=
  L.exchange_apply γ i j l t x (by rw [Complex.ofReal_natCast]; exact h.2)

theorem Rational.strings (h : L.Rational) (hij : i ≠ j) (hx : x ∈ L.weight γ) :
    ∃ v : Fin (Module.finrank ℂ (L.weight γ)) → L.V,
      (∑ k, v k) = x ∧ ∀ k, ∃ l, L.String γ i j l (v k) := by
  let S := L.weight γ
  let A := L.casimir γ i j
  have ha : A.IsSymmetric := isSymmetric_adjoint_mul_self _
  have hs : ∀ y ∈ S, A y ∈ S := fun _ hv ↦ h.casimir_stable i j hv
  let H := ha.restrict_invariant hs
  let e := H.eigenvectorBasis rfl
  let y : S := ⟨x,hx⟩
  refine ⟨fun k ↦ (e.repr y k) • (e k).val,?_,?_⟩
  · have he := congrArg S.subtype (e.sum_repr y)
    rw [map_sum] at he
    simpa only [map_smul] using! he
  · intro k
    have hn : (e k).val ≠ 0 := fun hz ↦ e.orthonormal.ne_zero k (Subtype.ext hz)
    have he : A (e k).val = (H.eigenvalues rfl k : ℂ) • (e k).val :=
      congrArg S.subtype (H.apply_eigenvectorBasis rfl k)
    obtain ⟨l,hl⟩ := h.casimir_level hij (e k).property hn he
    rw [hl] at he
    refine ⟨l,S.smul_mem _ (e k).property,?_⟩
    rw [map_smul,he,smul_comm]

theorem Rational.exchange_first (h : L.Rational) (hij : i ≠ j) (hx : x ∈ L.weight γ)
    (hsmall : ∀ y l, L.String γ i j l y → y ≠ 0 → l ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    L.exchange γ i j t x =
      x - ((t + diff γ i j / 2 + 1 : ℝ)⁻¹ : ℂ) • L.casimir γ i j x := by
  obtain ⟨v,hv,hk⟩ := h.strings hij hx
  rw [← hv,map_sum,map_sum,Finset.smul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨l,hl⟩ := hk k
  by_cases hz : v k = 0
  · simp [hz]
  rw [hl.exchange,hl.2]
  have he := hsmall _ _ hl hz
  interval_cases l
  · simp [level]
  · rw [scalar_one _ ht]
    simp only [level,one_mul,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,
      Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_ofNat,sub_smul,one_smul,
      smul_smul,Nat.cast_add,Nat.cast_one]
    congr 2
    ring

end Upq.Angular.Space
