import Upq.Aq.AlternatingLift
import Upq.ColumnCasimir
import Upq.TensorCasimir
import Upq.TensorTail
import Upq.PieriComponent

/-! # Alternating an additional defining factor -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {A B : Order n} {L M : Space n} {D R : Rows}
  {u v γ : Weight n} {t z : ℝ} {a b : ℤ}

namespace Space
variable {x y : (L.power (d+1)).V}

def swaps (L : Space n) (d : ℕ) : Module.End ℂ (L.power (d+1)).V :=
  ∑ i : Fin d, L.shuffle (swap 0 i.succ)

theorem swaps_apply (L : Space n) (x : (L.power (d+1)).V) :
    L.swaps d x = ∑ i : Fin d, L.shuffle (swap 0 i.succ) x := by
  rw [swaps,LinearMap.sum_apply]

def TailAlt (L : Space n) (d : ℕ) (x : (L.power (d+1)).V) :=
  ∀ i j : Fin d, i ≠ j → L.shuffle (swap i.succ j.succ) x = -x

theorem TailAlt.first (hx : L.TailAlt d x) (i : Fin d) :
    L.shuffle (swap 0 i.succ) (x - L.swaps d x) = -(x - L.swaps d x) := by
  rw [swaps_apply,← add_sum_erase univ (fun j : Fin d ↦ L.shuffle (swap 0 j.succ) x) (mem_univ i),
    map_sub,map_add,L.shuffle_product,swap_mul_self,L.shuffle_one,map_sum]
  have e (j) (h : j ∈ univ.erase i) :
      L.shuffle (swap 0 i.succ) (L.shuffle (swap 0 j.succ) x) = -L.shuffle (swap 0 j.succ) x := by
    have hij := (mem_erase.mp h).1
    have he := L.shuffle_swap (swap 0 j.succ) j.succ i.succ x
    rw [swap_apply_right,swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) ((Fin.succ_injective _).ne hij.symm),
      hx _ _ hij,map_neg] at he
    exact he.symm
  rw [sum_congr rfl e,sum_neg_distrib]
  abel

theorem TailAlt.alternate (hx : L.TailAlt d x) :
    L.Signed (d := d+1) (-1) (x - L.swaps d x) := by
  suffices h : ∀ i j : Fin (d+1), i ≠ j →
      L.shuffle (swap i j) (x - L.swaps d x) = -(x - L.swaps d x) from
    fun i j hij ↦ by simp [h i j hij]
  intro i j hij
  cases i using Fin.cases <;> cases j using Fin.cases
  · contradiction
  · exact hx.first _
  · rw [swap_comm,hx.first]
  · rename_i i j
    have he := L.shuffle_swap (swap 0 i.succ) 0 j.succ (x - L.swaps d x)
    rw [hx.first,map_neg,hx.first,neg_neg,swap_apply_left,
      swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hij.symm,map_neg] at he
    exact (neg_eq_iff_eq_neg.mp he.symm)

theorem TailAlt.components (L : Space n) (x : (L.power (d+1)).V) :
    L.TailAlt d x ↔ ∀ p, L.Signed (d := d) (-1) ((L.power d).component p x) := by
  have ht (i j : Fin d) (p) :
      (L.power d).component p (L.shuffle (swap i.succ j.succ) x) =
      L.shuffle (swap i j) ((L.power d).component p x) := by
    have e : swap i.succ j.succ 0 = (0 : Fin (d+1)) :=
      swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
    rw [L.shuffle_tail e (τ := swap i j) (fun k ↦ (Fin.succ_injective _).swap_apply _ _ _),
      tensor_component]
  constructor
  · intro hx p i j hij
    rw [← ht,hx i j hij,map_neg]
    simp
  · intro hx i j hij
    exact (L.power d).bundle_ext fun p ↦ by rw [ht,map_neg,(hx p).negated hij]

theorem swaps_equiv (L : Space n) (d : ℕ) (p q) (x : (L.power (d+1)).V) :
    (L.power (d+1)).E p q (L.swaps d x) = L.swaps d ((L.power (d+1)).E p q x) := by
  rw [swaps_apply,swaps_apply,map_sum]
  exact sum_congr rfl fun i _ ↦ L.shuffle_equiv _ p q x

theorem swaps_weight (hx : x ∈ (L.power (d+1)).weight γ) :
    L.swaps d x ∈ (L.power (d+1)).weight γ := by
  intro i
  rw [L.swaps_equiv,hx,map_smul]

section
/-! ## An excluded eigenvalue of the compact tensor Casimir

The content one below a box at the end of a vertical strip cannot be
the content of an addable box of the original diagram. -/

open Upq.Angular.Order

theorem Simple.excluded (hl : L.Simple γ) (p : Fin n) {x : L.Bundle}
    (h : omegaF L x = ((γ p:ℂ)-p.val-1) • x) : x = 0 := by
  obtain ⟨D,hD⟩ := (Space.External.pieri hl).1
  let b : ℤ := γ p - p.val - 1
  have hz : L.K b x = 0 := by
    rw [K_apply,h]
    simp [b]
  have he (i) (y : (D.L i).V) : ⟪x,(D.emb i).f y⟫_ℂ = 0 := by
    obtain ⟨ha,j,hj⟩ := hD.1 i
    have hm : (D.L i).Simple (γ + box j) := hj ▸ D.simple i
    have hn : b ≠ γ j - j.val := by
      unfold b
      rcases le_or_gt j p with he|he
      · have := hl.dominant he
        omega
      · rw [hj] at ha
        have hc := ha he.le
        simp [box,he.ne] at hc
        have he' : p.val < j.val := he
        omega
    have hn' : (b:ℂ) - ((γ j:ℂ)-j.val) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
    have hp := K_symmetric hl.rational b x ((D.emb i).f y)
    rw [hz,inner_zero_left,K_apply,(D.emb i).tensor_eigenvalue hl hm,
      ← sub_smul,inner_smul_right] at hp
    exact (mul_eq_zero.mp hp.symm).resolve_left hn'
  obtain ⟨y,hy⟩ := D.complete x
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  exact (congrArg (fun y ↦ ⟪x,y⟫_ℂ) hy).trans (by rw [inner_sum]; exact sum_eq_zero fun i _ ↦ he _ _)

theorem Simple.alternate_ne (hl : L.Simple γ) (p : Fin n)
    (hn : x ≠ 0) (he : omegaF (L.power d) x = ((γ p:ℂ)-p.val) • x) :
    x - L.swaps d x ≠ 0 := by
  intro h
  apply hn
  have hc (I : Indices d n) : L.column I x = 0 := by
    apply hl.excluded p
    have hh := L.column_omega I x
    have hs := congrArg (L.column I) (sub_eq_zero.mp h)
    rw [swaps_apply,map_sum] at hs
    rw [he,map_smul,← hs] at hh
    rw [sub_smul,one_smul,hh,add_sub_cancel_right]
  apply L.entries_ext
  intro J
  rw [map_zero,← Fin.cons_self_tail J,← L.column_apply,hc,map_zero]

theorem Embedding.all_signed {U : Space n} {δ : Weight n} (hu : U.Simple δ)
    (e : U.Embedding (L.power d)) {w : U.V} (hw : e.f w ≠ 0)
    (hs : L.Signed (d := d) (-1) (e.f w)) (v : U.V) :
    L.Signed (d := d) (-1) (e.f v) := by
  intro i j hij
  let S := LinearMap.ker ((((-1:ℝ):ℂ) • L.shuffle (swap i j) - 1) ∘ₗ e.f)
  have he (z) : z ∈ S ↔ ((-1:ℝ):ℂ) • L.shuffle (swap i j) (e.f z) = e.f z := by
    simp only [S,mem_ker,comp_apply,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,sub_eq_zero]
  have ht : U.Stable S := by
    intro p q z hz
    rw [he,← e.equiv,← L.shuffle_equiv,← map_smul,(he z).mp hz]
  exact (he v).mp (hu.mem_stable ht (x := w) (fun h ↦ hw (by rw [h,map_zero]))
    ((he w).mpr (hs i j hij)) v)

theorem tensor_omega (e : M.Embedding L) (x : M.Bundle) :
    omegaF L (e.tensor.f x) = e.tensor.f (omegaF M x) := by
  change omegaF L (M.tensorMap L e.f x) = M.tensorMap L e.f _
  apply L.bundle_ext
  intro i
  simp only [casimir_apply,tensor_component,map_sum,e.equiv]
end

end Space

section
/-! ## Exterior Pieri existence from the one-box rule -/

variable {I J : Indices d n} {x : (L.power d).V}

namespace Space

def ExteriorHighest (L : Space n) (d : ℕ) (γ : Weight n) :=
  ∃ x ∈ (L.power d).weight γ, x ≠ 0 ∧ L.Signed (d := d) (-1) x ∧
    ∀ i j, i < j → (L.power d).E i j x = 0

theorem ExteriorHighest.extend {δ : Weight n} (hl : L.Simple δ) (p : Fin n)
    (ha : Antitone γ) (hb : Antitone (γ - box p)) (he : (γ - box p) p = δ p)
    (h : L.ExteriorHighest d (γ - box p)) : L.ExteriorHighest (d+1) γ := by
  obtain ⟨u,hu,hu₀,hs,hk⟩ := h
  obtain ⟨U,hU⟩ := Space.External.simple hb
  obtain ⟨e,w,rfl⟩ := Space.External.highestCopy hU (hl.rational.power d) hu hu₀ hk
  obtain ⟨v,hv,hv₀,hk'⟩ := Opposition.highest_exists ha hU
  obtain ⟨V,hV⟩ := Space.External.simple ha
  obtain ⟨f,y,rfl⟩ := Space.External.highestCopy hV hU.rational.defining hv hv₀ hk'
  have hv' : V.Simple (γ - box p + box p) := by rwa [sub_add_cancel]
  let x := e.tensor.f (f.f y)
  have hx : x ∈ (L.power (d+1)).weight γ := e.tensor.weight hv
  have hn : x ≠ 0 := fun h ↦ hv₀ (e.tensor.injective (h.trans (map_zero _).symm))
  have ht : L.TailAlt d x := by
    rw [TailAlt.components]
    intro i
    change L.Signed (d := d) (-1) ((L.power d).component i (U.tensorMap _ e.f (f.f y)))
    rw [tensor_component]
    exact Embedding.all_signed hU e hu₀ hs _
  refine ⟨x - L.swaps d x,Submodule.sub_mem _ hx (swaps_weight hx),
    hl.alternate_ne p hn ?_,ht.alternate,?_⟩
  · unfold x
    rw [tensor_omega,f.tensor_eigenvalue hU hv',he,map_smul]
  · intro i j hij
    have hkx : (L.power (d+1)).E i j x = 0 := by
      exact (e.tensor.equiv _ _ _).trans (by rw [hk' i j hij,map_zero])
    rw [map_sub,L.swaps_equiv,hkx,map_zero,sub_zero]

theorem exterior_pieri (ha : Antitone γ) (hi : StrictMono I) (hl : L.Simple (γ - boxes I)) :
    L.ExteriorHighest d γ := by
  induction d generalizing γ with
  | zero =>
    rw [show boxes I = 0 by simp [boxes],sub_zero] at hl
    obtain ⟨x,hx,hn,hk⟩ := hl.highest
    exact ⟨x,hx,hn,fun i ↦ Fin.elim0 i,hk⟩
  | succ d ih =>
    let p := I (Fin.last d)
    let J : Indices d n := I ∘ Fin.castSucc
    have hj : StrictMono J := hi.comp Fin.strictMono_castSucc
    have he : γ - box p - boxes J = γ - boxes I := by
      rw [sub_sub,add_comm]
      congr 1
      rw [boxes,boxes,Fin.sum_univ_castSucc (n := d) (f := fun i ↦ box (I i))]
      rfl
    have hz (j : Fin n) (h : p < j) : boxes I j = 0 := by
      rw [boxes_of_injective hi.injective,if_neg]
      rintro ⟨k,rfl⟩
      exact h.not_ge (hi.monotone (Fin.le_last k))
    have hp : boxes I p = 1 := by
      rw [boxes_of_injective hi.injective,if_pos ⟨Fin.last d,rfl⟩]
    have hb : Antitone (γ - box p) := by
      intro i j h
      rcases h.eq_or_lt with rfl|h'
      · exact le_rfl
      have hm := ha h
      by_cases hi' : i = p
      · subst i
        have hc := hl.dominant h
        rw [Pi.sub_apply,Pi.sub_apply,hp,hz j h'] at hc
        simpa [box,h'.ne'] using hc
      · simp only [Pi.sub_apply,box,if_neg hi']
        split <;> omega
    apply ExteriorHighest.extend hl p ha hb
    · simp [hp,box]
    · exact ih hb hj (he.symm ▸ hl)

theorem Simple.prescribed_exterior (ha : Antitone γ) (hi : StrictMono I)
    (hl : L.Simple (γ - boxes I)) {v : L.V} (hv : v ∈ L.weight (γ - boxes I)) :
    ∃ x ∈ (L.power d).weight γ, L.Signed (d := d) (-1) x ∧
      (∀ i j, i < j → (L.power d).E i j x = 0) ∧ L.entry I x = v := by
  obtain ⟨x,hx,hn,hs,hk⟩ := exterior_pieri ha hi hl
  obtain ⟨c,rfl⟩ := hl.highest_multiple (entry_weight hx I) (greatest_entry hl ha hi hx hs hk hn) hv
  exact ⟨c • x,Submodule.smul_mem _ _ hx,hs.scale c,
    fun p q h ↦ by rw [map_smul,hk p q h,smul_zero],map_smul _ _ _⟩

end Space
end

end Upq.Angular

end
