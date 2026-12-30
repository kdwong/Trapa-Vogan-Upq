import SharedGK.Modules.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

noncomputable section

open MvPolynomial Finsupp
open scoped BigOperators

namespace ClassicalFPP

variable {K I : Type*} [Field K] [CharZero K] [Fintype I]

local notation "P" => MvPolynomial I K
local notation "ψ" => weightedHomogeneousComponent (R := K)

omit [CharZero K] in
private theorem derivation_apply_eq_sum (D : Derivation K P P) (A B : I → P)
    (h : ∀ j, D (X j) = A j + B j) (f : P) :
    D f = ∑ j : I, (A j + B j) * pderiv j f := by
  classical
  have heval (q : P) : (∑ j : I, (A j + B j) • pderiv j) q =
      ∑ j : I, (A j + B j) * pderiv j q := by
    change Derivation.coeFnAddMonoidHom (∑ j : I, (A j + B j) • pderiv j) q = _
    rw [map_sum]
    simp only [Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply,
      Derivation.smul_apply, smul_eq_mul]
  suffices e : D = ∑ j : I, (A j + B j) • pderiv j from
    (DFunLike.congr_fun e f).trans (heval f)
  apply MvPolynomial.derivation_ext
  intro j
  rw [heval, h]
  simp [Pi.single_apply, mul_ite]

omit [CharZero K] in
private theorem bottom_component_derivation (w : I → ℕ) (hw : ∀ j, w j ≤ 1)
    (D : Derivation K P P) (A B : I → P)
    (hD : ∀ j, D (X j) = A j + B j)
    (hA : ∀ j, (A j).IsWeightedHomogeneous w 0)
    (hB : ∀ j, (B j).IsWeightedHomogeneous w 1)
    (i : I) (hi : w i = 1) (hz : ∀ j, w j = 1 → j ≠ i → A j = 0)
    (f : P) {m : ℕ} (hm : 0 < m)
    (hlow : ∀ r < m, ψ w r f = 0) (hne : ψ w m f ≠ 0) :
    ψ w (m - 1) (D f) = A i * pderiv i (ψ w m f) := by
  classical
  have hterm (r : ℕ) (hr : m ≤ r) :
      ψ w (m - 1) (D (ψ w r f)) =
        if r = m then A i * pderiv i (ψ w m f) else 0 := by
    have hp (j : I) : (pderiv j (ψ w r f)).IsWeightedHomogeneous w (r - w j) :=
      (weightedHomogeneousComponent_isWeightedHomogeneous r f).pderiv (by have := hw j; omega)
    have hBj (j : I) : ψ w (m - 1) (B j * pderiv j (ψ w r f)) = 0 :=
      ((hB j).mul (hp j)).weightedHomogeneousComponent_ne _ (by have := hw j; omega)
    rw [derivation_apply_eq_sum D A B hD, map_sum, Finset.sum_eq_single i]
    · rw [add_mul, map_add, hBj, add_zero]
      by_cases he : r = m
      · subst r
        rw [if_pos rfl]
        apply IsWeightedHomogeneous.weightedHomogeneousComponent_same
        simpa only [zero_add, hi] using (hA i).mul (hp i)
      · rw [if_neg he]
        apply ((hA i).mul (hp i)).weightedHomogeneousComponent_ne
        omega
    · intro j _ hj
      rw [add_mul, map_add, hBj, add_zero]
      by_cases h : w j = 1
      · rw [hz j h hj, zero_mul, map_zero]
      · apply ((hA j).mul (hp j)).weightedHomogeneousComponent_ne
        have := hw j
        omega
    · simp
  let H := weightedHomogeneousComponent_finsupp (w := w) f
  let S : Finset ℕ := H.toFinset
  have hs : (∑ r ∈ S, ψ w r f) = f :=
    (finsum_eq_sum _ H).symm.trans (finsum_weightedHomogeneousComponent w f)
  have hmS : m ∈ S := H.mem_toFinset.mpr hne
  calc
    ψ w (m - 1) (D f) = ∑ r ∈ S, ψ w (m - 1) (D (ψ w r f)) :=
      (congrArg (fun q : P ↦ ψ w (m - 1) (D q)) hs.symm).trans (by simp only [map_sum])
    _ = A i * pderiv i (ψ w m f) := by
      rw [Finset.sum_eq_single_of_mem m hmS]
      · simpa using hterm m le_rfl
      · intro r _ hr
        by_cases he : r < m
        · rw [hlow r he, map_zero, map_zero]
        · rw [hterm r (Nat.le_of_not_gt he), if_neg hr]

/-- Stability under derivations whose weight-lowering terms differentiate each
weight-one variable forces a subspace with zero weight-zero component to vanish. -/
theorem eq_bot_of_stable_under_weight_lowering_derivations
    (w : I → ℕ) (hw : ∀ j, w j ≤ 1) (W : Submodule K P)
    (hzero : ∀ f ∈ W, ψ w 0 f = 0)
    (D : I → Derivation K P P) (A B : I → I → P)
    (hstable : ∀ i, w i = 1 → ∀ f ∈ W, D i f ∈ W)
    (hD : ∀ i j, D i (X j) = A i j + B i j)
    (hA : ∀ i j, (A i j).IsWeightedHomogeneous w 0)
    (hB : ∀ i j, (B i j).IsWeightedHomogeneous w 1)
    (hdiag : ∀ i, w i = 1 → A i i ≠ 0)
    (hoff : ∀ i j, w i = 1 → w j = 1 → j ≠ i → A i j = 0) : W = ⊥ := by
  classical
  by_contra hn
  obtain ⟨f, hf, hfn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hsome : ∃ m : ℕ, ∃ f ∈ W, ψ w m f ≠ 0 := by
    by_contra! h
    apply hfn
    rw [← finsum_weightedHomogeneousComponent w f]
    simp only [h _ f hf, finsum_zero]
  let m := Nat.find hsome
  obtain ⟨p, hp, hpn⟩ := Nat.find_spec hsome
  change ψ w m p ≠ 0 at hpn
  have hm : 0 < m := Nat.pos_of_ne_zero fun he ↦ by
    rw [he] at hpn
    exact hpn (hzero p hp)
  have hlow (f : P) (hf : f ∈ W) (r : ℕ) (hr : r < m) : ψ w r f = 0 := by
    by_contra h
    exact Nat.find_min hsome hr ⟨f, hf, h⟩
  have hpd (i : I) (hi : w i = 1) : pderiv i (ψ w m p) = 0 := by
    have hz := hlow (D i p) (hstable i hi p hp) (m - 1) (by omega)
    rw [bottom_component_derivation w hw (D i) (A i) (B i) (hD i) (hA i) (hB i)
      i hi (fun j hj hne ↦ hoff i j hi hj hne) p hm (hlow p hp) hpn] at hz
    exact (mul_eq_zero.mp hz).resolve_left (hdiag i hi)
  have hE := (weightedHomogeneousComponent_isWeightedHomogeneous m p (w := w)).sum_weight_X_mul_pderiv
  have hs : (∑ i : I, w i • (X i * pderiv i (ψ w m p))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : w i = 1
    · simp [hpd i hi]
    · have h : w i = 0 := by have := hw i; omega
      simp [h]
  rw [hs, nsmul_eq_mul] at hE
  exact hpn ((mul_eq_zero.mp hE.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)))

end ClassicalFPP

