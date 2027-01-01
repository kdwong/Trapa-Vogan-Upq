import Upq.GridRestriction

/-! # A polynomial vanishing criterion for the extremal columns -/

noncomputable section
open MvPolynomial Finset
namespace Upq.Oscillator.Grid

variable {σ α β : Type}
open Classical


/-- If the derivatives in the omitted directions preserve a space
of polynomials vanishing on a coordinate subspace, that space is zero. -/
theorem vanishing (u : α → σ) (P : MvPolynomial σ ℂ → Prop)
    (hp : ∀ f, P f → restrictZero u f = 0)
    (hd : ∀ f, P f → ∀ i, P (pderiv (u i) f)) {f : MvPolynomial σ ℂ} (hf : P f) :
    f = 0 := by
  suffices H : ∀ d : ℕ, ∀ m : σ →₀ ℕ, m.degree ≤ d →
      ∀ g, P g → m ∉ g.support by
    by_contra hn
    obtain ⟨m,hm⟩ := support_nonempty.mpr hn
    exact H m.degree m le_rfl f hf hm
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro m h g hg hm
    obtain ⟨i,hi⟩ := restricted_zero.mp (hp _ hg) m hm
    have hle : Finsupp.single (u i) 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    have he := tsub_add_cancel_of_le hle
    have hd' := congrArg Finsupp.degree he
    rw [map_add,Finsupp.degree_single] at hd'
    apply ih (m - Finsupp.single (u i) 1).degree (by omega) _ le_rfl _ (hd _ hg i)
    rw [mem_support_iff,coeff_pderiv,he]
    exact mul_ne_zero (mem_support_iff.mp hm) (by norm_cast)

variable [Fintype α]

theorem independent_variables (a : α → α → σ) (ha : Function.Injective (Function.uncurry a))
    (v : α → MvPolynomial σ ℂ) (h : ∀ i, ∑ j, X (a i j) * v j = 0) : ∀ j, v j = 0 := by
  let M : Matrix α α (MvPolynomial σ ℂ) := Matrix.of fun i j ↦ X (a i j)
  let e : σ → ℂ := Function.extend (Function.uncurry a)
    (Function.uncurry (1 : Matrix α α ℂ)) (fun _ ↦ 0)
  have he : (eval e).mapMatrix M = 1 := by
    ext i j
    rw [RingHom.mapMatrix_apply,Matrix.map_apply]
    change eval e (X (a i j)) = _
    rw [eval_X]
    exact ha.extend_apply _ _ (i,j)
  have hM : M.det ≠ 0 := by
    intro hz
    have hd := (eval e).map_det M
    rw [he,hz,map_zero,Matrix.det_one] at hd
    exact zero_ne_one hd
  have h0 : M.mulVec v = M.mulVec 0 := by rw [Matrix.mulVec_zero]; exact funext h
  exact fun j ↦ congrFun (Matrix.mulVec_injective_of_det_ne_zero hM h0) j

end Upq.Oscillator.Grid
end
