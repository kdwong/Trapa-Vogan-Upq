import Upq.ExchangeSymmetry
import Mathlib.Tactic.Abel

/-! # Unitary implementation of permutations

For an involution σ the operator H = ∑ᵢ E_{σi,i} is Hermitian.
Conjugation by the sign (−1)^⌊H/2⌋ realizes σ on the matrix units.
-/

noncomputable section
open LinearMap Equiv Finset
open scoped InnerProductSpace
namespace Upq.Angular.Space
open Hermitian
variable {n : ℕ} {L : Space n}

private def parity (t : ℝ) := (-1 : ℝ) ^ ⌊t / 2⌋

private theorem shift_two (t : ℝ) : parity (t+2) = -parity t := by
  unfold parity
  rw [show (t+2)/2 = t/2+1 by ring,Int.floor_add_one,zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  simp

private theorem cancel_double {V : Type} [AddCommGroup V] [Module ℂ V] {x y : V}
    (h : x+x = y+y) : x = y := by
  have he : (2 : ℂ) • (x-y) = 0 := by rw [smul_sub,two_smul,two_smul,h,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left (by norm_num))

private theorem sign_action {H : Module.End ℂ L.V} (hh : H.IsSymmetric)
    {s : ℝ} {x y z : L.V} (hx : H x = (s : ℂ) • x)
    (hy : H y = (s : ℂ) • y + (z+z)) (hz : H z = (s : ℂ) • z + (y+y)) :
    spectral hh parity (x+y) = (parity s : ℂ) • (x-y) := by
  have hp : H (y+z) = ((s+2 : ℝ) : ℂ) • (y+z) := by
    rw [map_add,hy,hz,Complex.ofReal_add,Complex.ofReal_ofNat,add_smul,two_smul,smul_add]; abel
  have hm : H (y-z) = ((s-2 : ℝ) : ℂ) • (y-z) := by
    rw [map_sub,hy,hz,Complex.ofReal_sub,Complex.ofReal_ofNat,sub_smul,two_smul,smul_sub]; abel
  have hs : parity (s-2) = -parity s := by simpa using congrArg Neg.neg (shift_two (s-2)).symm
  have e := congrArg₂ (· + ·) (spectral_eigen hh parity hp) (spectral_eigen hh parity hm)
  rw [← map_add,show y+z+(y-z) = y+y by abel,shift_two,hs,← smul_add,
    show y+z+(y-z) = y+y by abel,map_add,smul_add] at e
  rw [map_add,spectral_eigen hh parity hx,cancel_double e,Complex.ofReal_neg,neg_smul,
    smul_sub,sub_eq_add_neg]

private theorem involution (hl : L.Rational) (π : Perm (Fin n)) (hp : Function.Involutive π) :
    ∃ f : Module.End ℂ L.V, (∀ x y, ⟪f x,f y⟫_ℂ = ⟪x,y⟫_ℂ) ∧
      ∀ i j x, L.E (π i) (π j) (f x) = f (L.E i j x) := by
  let H := ∑ i, L.E (π i) i
  have hh : H.IsSymmetric := by
    intro x y
    unfold H
    rw [LinearMap.sum_apply,LinearMap.sum_apply,sum_inner,inner_sum]
    simp_rw [hl.hermitian]
    simpa only [hp _] using (Equiv.sum_comp π (fun i ↦ ⟪x,L.E (π i) i y⟫_ℂ))
  let f := spectral hh parity
  let e := hh.eigenvectorBasis rfl
  have ha (i) : H (e i) = ((hh.eigenvalues rfl i) : ℂ) • e i := hh.apply_eigenvectorBasis rfl i
  have hb (a b : Fin n) (x : L.V) :
      H (L.E a b x) - L.E a b (H x) = L.E (π a) b x - L.E a (π b) x := by
    unfold H
    rw [LinearMap.sum_apply,LinearMap.sum_apply,map_sum,← sum_sub_distrib]
    simp_rw [hl.bracket,show ∀ k, π k = b ↔ k = π b from fun _ ↦ hp.eq_iff]
    rw [sum_sub_distrib]
    simp
  refine ⟨f,?_,?_⟩
  · intro x y
    change ⟪spectral hh parity x,spectral hh parity y⟫_ℂ = _
    rw [spectral_symmetric hh parity]
    suffices f (f y) = y from congrArg (fun z ↦ ⟪x,z⟫_ℂ) this
    rw [← e.sum_repr y,map_sum,map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have ht : ∀ s, parity s * parity s = 1 := by
      intro s; unfold parity
      rw [← mul_zpow]; simp
    unfold f
    rw [map_smul,map_smul,spectral_eigen hh parity (ha i),map_smul,spectral_eigen hh parity (ha i),
      smul_smul (parity _ : ℂ) (parity _ : ℂ),← Complex.ofReal_mul,ht,Complex.ofReal_one,one_smul]
  · intro i j x
    rw [← e.sum_repr x,map_sum,map_sum,map_sum,map_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [map_smul,map_smul,map_smul,map_smul]
    congr 1
    let v := e k
    let s := hh.eigenvalues rfl k
    have he (a b) : H (L.E a b v) =
        (s : ℂ) • L.E a b v + (L.E (π a) b v - L.E a (π b) v) := by
      rw [sub_eq_iff_eq_add.mp (hb a b v),show H v = _ from ha k,map_smul,add_comm]
    let a := L.E i j v
    let b := L.E (π i) (π j) v
    let c := L.E (π i) j v
    let d := L.E i (π j) v
    have hx : H (a+b) = (s : ℂ) • (a+b) := by
      unfold a b; rw [map_add,he,he,hp i,hp j,smul_add]; abel
    have hy : H (a-b) = (s : ℂ) • (a-b) + ((c-d)+(c-d)) := by
      unfold a b c d; rw [map_sub,he,he,hp i,hp j,smul_sub]; abel
    have hz : H (c-d) = (s : ℂ) • (c-d) + ((a-b)+(a-b)) := by
      unfold a b c d; rw [map_sub,he,he,hp i,hp j,smul_sub]; abel
    have h := sign_action hh hx hy hz
    rw [show a+b+(a-b) = a+a by abel,show a+b-(a-b) = b+b by abel,map_add,smul_add] at h
    unfold f
    rw [spectral_eigen hh parity (ha k),map_smul]
    exact (cancel_double h).symm

theorem External.permutation (hl : L.Rational) (π : Perm (Fin n)) :
    ∃ f : Module.End ℂ L.V, (∀ x y, ⟪f x,f y⟫_ℂ = ⟪x,y⟫_ℂ) ∧
      ∀ i j x, L.E (π i) (π j) (f x) = f (L.E i j x) := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => exact ⟨LinearMap.id,fun _ _ ↦ rfl,fun _ _ _ ↦ rfl⟩
  | swap_mul π a b _ ih =>
    obtain ⟨f,hf,he⟩ := ih
    obtain ⟨g,hg,hd⟩ := involution hl (swap a b) (fun i ↦ by simp)
    exact ⟨g.comp f,fun x y ↦ (hg _ _).trans (hf x y),fun i j x ↦
      (hd (π i) (π j) (f x)).trans (congrArg g (he i j x))⟩

end Upq.Angular.Space
