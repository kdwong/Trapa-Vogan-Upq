import Upq.Aq.ShiftedTypes
import Upq.Aq.Support

/-! # Ordering the compact coordinates within each Levi factor -/

noncomputable section
open ClassicalFPP Function Equiv
open scoped Classical
namespace Upq.Aq.Blocks.Factors
open Rows

private theorem sorted {n m l : ℕ} (a : Fin n → Fin l) {k : Fin l}
    (x : Fin n → ℝ) (y : Fin m → ℝ) (d : ℝ) (hx : Antitone x) (hy : Antitone y)
    (e : Fin m ≃ {i // a i = k}) (h : ∀ i, x (e i).val = y i + d) :
    ∃ f : Fin m ≃ {i // a i = k}, StrictMono (fun i ↦ (f i).val) ∧
      ∀ i, x (f i).val = y i + d := by
  let σ := Tuple.sort fun i ↦ (e i).val
  have hm : Monotone (fun i ↦ (e (σ i)).val) := Tuple.monotone_sort (fun i ↦ (e i).val)
  have hi : StrictMono (fun i ↦ (e (σ i)).val) :=
    hm.strictMono_of_injective (fun _ _ he ↦ σ.injective (e.injective (Subtype.ext he)))
  let v (i) := y i + d
  have h₁ : Antitone (v ∘ σ) := by
    intro i j hij
    change y (σ j) + d ≤ y (σ i) + d
    rw [← h,← h]
    exact hx (hm hij)
  have h₂ : Antitone (v ∘ Equiv.refl _) := fun i j hij ↦ add_le_add_left (hy hij) d
  exact ⟨σ.trans e,hi,fun i ↦ (h (σ i)).trans (congrFun (Tuple.unique_antitone h₁ h₂) i)⟩

private theorem positions {n m l : ℕ} {r : Fin l → ℕ}
    (pos : Fin n → Fin m) (block : Fin m → Fin l) (a : Fin n → Fin l)
    (ha : Monotone a) (x : Fin n → ℝ) (hx : Antitone x)
    (y : ∀ k, Fin (r k) → ℝ) (hy : ∀ k, Antitone (y k)) (d : Fin l → ℝ)
    (e : ∀ k, ∃ u : Fin (r k) ≃ {i // a i = k}, ∀ i, x (u i).val = y k i + d k)
    (g : ∀ k, Fin (r k) → Fin m) (hi : ∀ k, Injective (g k))
    (hb : ∀ k i, block (g k i) = k)
    (hp : ∀ k i, g k i ∈ Set.range pos) :
    ∃ σ : Perm (Fin n), Monotone (fun i ↦ block (pos (σ i))) ∧
      ∀ k, ∃ u : Fin (r k) → Fin n, StrictMono u ∧
        ∀ i, pos (σ (u i)) = g k i ∧ x (u i) = y k i + d k := by
  choose f hf hh using fun k ↦ (e k).elim (sorted a x (y k) (d k) hx (hy k))
  choose t ht using fun i ↦ hp (a i) ((f (a i)).symm ⟨i,rfl⟩)
  have he (i) : block (pos (t i)) = a i := by rw [ht,hb]
  have hmap (k) (i : Fin (r k)) : pos (t (f k i).val) = g k i := by
    generalize h : f k i = w
    obtain ⟨j,hj⟩ := w
    subst k
    rw [ht]
    exact congrArg (g (a j)) ((f _).symm_apply_eq.mpr h.symm)
  have hinj : Injective t := by
    intro i j hij
    have h : a i = a j := by rw [← he,← he j,hij]
    let u : {k // a k = a i} := ⟨i,rfl⟩
    let v : {k // a k = a i} := ⟨j,h.symm⟩
    obtain ⟨s,hs⟩ := (f _).surjective u
    obtain ⟨r,hr⟩ := (f _).surjective v
    have h₁ : g (a i) s = g (a i) r := by rw [← hmap,← hmap,hs,hr]; exact congrArg pos hij
    exact congrArg Subtype.val (hs.symm.trans ((congrArg (f _) (hi _ h₁)).trans hr))
  refine ⟨Equiv.ofBijective t ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,rfl⟩),?_,
    fun k ↦ ⟨_,hf k,fun i ↦ ⟨hmap k i,hh k i⟩⟩⟩
  exact fun i j hij ↦ (he i).trans_le ((ha hij).trans_eq (he j).symm)

variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} {P : Parabolic G I}
  {F : Factors P} {μ : Dominant p q} {ξ : F.Types}

/-- Order each row according to the parabolic, retaining the
highest-weight order within each Levi factor. -/
structure OrderedShift (F : Factors P) (ξ : F.Types) (μ : Dominant p q) where
  σ : Perm (Fin p)
  τ : Perm (Fin q)
  ordered : Rows.Ordered (p := p) (q := q)
    (P.weights Parabolic.slope ∘ reorder σ τ)
  upper : ∀ k, ∃ u : Fin (F.r k) → Fin p, StrictMono u ∧ ∀ i,
    reorder σ τ (first q (u i)) = (F.u k).idx (first (F.s k) i) ∧
      μ.val.top (u i) = (ξ k).val.top i + rowShift I true k
  lower : ∀ k, ∃ u : Fin (F.s k) → Fin q, StrictMono u ∧ ∀ i,
    reorder σ τ (second p (u i)) = (F.u k).idx (second (F.r k) i) ∧
      μ.val.bottom (u i) = (ξ k).val.bottom i + rowShift I false k

theorem Shifted.order (h : F.Shifted ξ μ) : Nonempty (F.OrderedShift ξ μ) := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  obtain ⟨σ,hσ,hu⟩ := positions (r := F.r) (first q) P.layout.block a ha μ.val.top μ.property.1
    (fun k ↦ (ξ k).val.top) (fun k ↦ (ξ k).property.1) (rowShift I true) (fun k ↦ (he k).1)
    (fun k i ↦ (F.u k).idx (first (F.s k) i))
    (fun k ↦ (F.u k).idx.injective.comp (finSumFinEquiv.injective.comp Sum.inl_injective))
    (fun k i ↦ (F.u k).member _) (fun k i ↦ first_range.mpr
      (((F.u k).rows _).mpr (first_lt _)))
  obtain ⟨τ,hτ,hv⟩ := positions (r := F.s) (second p) P.layout.block b hb μ.val.bottom μ.property.2.1
    (fun k ↦ (ξ k).val.bottom) (fun k ↦ (ξ k).property.2.1) (rowShift I false) (fun k ↦ (he k).2)
    (fun k i ↦ (F.u k).idx (second (F.r k) i))
    (fun k ↦ (F.u k).idx.injective.comp (finSumFinEquiv.injective.comp Sum.inr_injective))
    (fun k i ↦ (F.u k).member _) (fun k i ↦ second_range.mpr
      (le_of_not_gt (fun h ↦ (not_lt.mpr (le_second i)) (((F.u k).rows _).mp h))))
  have hu' (i : Fin p) : reorder σ τ (first q i) = first q (σ i) := by simp [reorder,first]
  have hv' (i : Fin q) : reorder σ τ (second p i) = second p (τ i) := by simp [reorder,second]
  refine ⟨σ,τ,⟨?_,?_⟩,by simpa only [hu'] using hu,by simpa only [hv'] using hv⟩
  · intro i j hij
    simp only [Parabolic.weights,Function.comp_apply,hu',Complex.intCast_re]
    exact_mod_cast Parabolic.slope_anti (Fin.le_def.mp (hσ hij))
  intro i j hij
  simp only [Parabolic.weights,Function.comp_apply,hv',Complex.intCast_re]
  exact_mod_cast Parabolic.slope_anti (Fin.le_def.mp (hτ hij))

end Upq.Aq.Blocks.Factors
end
