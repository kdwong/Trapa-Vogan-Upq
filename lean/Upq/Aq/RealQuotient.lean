import Upq.Aq.RealCharacter
import Upq.Aq.PairedProjection

/-! # Irreducible quotients of finite-dimensional real parabolic modules -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

variable {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]

namespace Fibre
variable {D : Units q h V} {E : Units q h U}

/-- A compact residual module and two characters for each paired line. -/
def inflate (b : Pos q → ℤ) (L : Space h) : Units q h L.V
  | .inl i, .inl j => if i = j then (b i : ℂ) • LinearMap.id else 0
  | .inr i, .inr j => L.E i j
  | _, _ => 0

abbrev standard (p : ℕ) (σ : Perm (Fin q)) (x : AllSlots q h → ℤ) :=
  inflate (paired (raw p σ x)) (residualSpace p x)

def Map (σ : Perm (Fin q)) (D : Units q h V) (E : Units q h U) (f : V →ₗ[ℂ] U) : Prop :=
  ∀ i j, level σ i ≤ level σ j → ∀ v, f (D i j v) = E i j (f v)

structure OnLevi (D : Units q h V) (E : Units q h U) (f : V →ₗ[ℂ] U) : Prop where
  lines : ∀ i v, f (D (.inl i) (.inl i) v) = E (.inl i) (.inl i) (f v)
  remaining : ∀ i j v, f (D (rest i) (rest j) v) = E (rest i) (rest j) (f v)

theorem Map.levi {f : V →ₗ[ℂ] U} (hf : Map σ D E f) : OnLevi D E f :=
  ⟨fun _ ↦ hf _ _ le_rfl,fun i j ↦ hf (rest i) (rest j) le_rfl⟩

theorem Map.kernel {f : V →ₗ[ℂ] U} (hf : Map σ D E f) : Stable σ D (LinearMap.ker f) := by
  intro i j hij v hv
  rw [LinearMap.mem_ker,hf _ _ hij,LinearMap.mem_ker.mp hv,map_zero]

theorem map_of_radical {L : Space h} {b : Pos q → ℤ} {f : V →ₗ[ℂ] L.V}
    (hf : OnLevi D (inflate b L) f)
    (hr : ∀ i j, level σ i < level σ j → ∀ v, f (D i j v) = 0) :
    Map σ D (inflate b L) f := by
  rintro ((i|i)|i) ((j|j)|j) hij v
  all_goals first | exact hf.remaining i j v | skip
  all_goals
    rcases hij.eq_or_lt with he|he
    · simp only [level] at he
      first | omega | (have e : i = j := σ.symm.injective (Fin.ext (by omega))
                       subst j
                       exact hf.lines _ _)
    · rw [hr _ _ he]
      simp only [inflate]
      first | rfl | (rw [if_neg (fun h ↦ he.ne (by rw [h]))]; rfl)

theorem from_extreme [FiniteDimensional ℂ V] (hd : Integral σ D)
    {v : V} (hv : WeightVector D x v) (hn : v ≠ 0)
    (hk : ∀ i j : Fin h, i < j → D (rest i) (rest j) v = 0) :
    Antitone (fun i ↦ x (rest i)) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl|hij
  · exact le_rfl
  have hh : ∀ k : Fin h, residual D (.inr k) (.inr k) v = ((x (rest k):ℝ):ℂ) • v :=
    fun k ↦ by rw [Complex.ofReal_intCast]; exact hv _
  exact Int.cast_le (R := ℝ) |>.mp
    (hd.rational.primitive_le (i := .inr i) (j := .inr j) hn rfl
      (fun he ↦ hij.ne (Sum.inr.inj he)) (hh i) (hh j) (hk i j hij))

private theorem residual_top {v : V} (hv : WeightVector D x v)
    (hk : ∀ i j : Fin h, i < j → D (rest i) (rest j) v = 0)
    (ha : Antitone (fun i ↦ x (rest i))) :
    v ∈ Compact.highest (residual D) (dominantLower 0 ha) := by
  rintro (i|i) (j|j) hij
  · exact i.elim0
  · exact i.elim0
  · exact j.elim0
  change i ≤ j at hij
  rcases hij.eq_or_lt with rfl|h
  · simp [residual,hv (rest i),dominantLower,lowerType]
  · simp [residual,hk i j h,h.ne]

private theorem simple_top {L : Space h} {δ : Weight h} (hl : L.Simple δ) :
    ∃ w ∈ Compact.highest (L.inflate 0) (dominantLower 0 hl.dominant), w ≠ 0 := by
  obtain ⟨w,hw,hn,hk⟩ := hl.highest
  refine ⟨w,?_,hn⟩
  rintro (i|i) (j|j) hij
  · exact i.elim0
  · exact i.elim0
  · exact j.elim0
  change i ≤ j at hij
  rcases hij.eq_or_lt with rfl|h
  · simp [Space.inflate,hw i,dominantLower,lowerType]
  · simp [Space.inflate,hk i j h,h.ne]

theorem split_extreme [FiniteDimensional ℂ V] (hd : Integral σ D)
    {v : V} (hv : WeightVector D x v) (hn : v ≠ 0)
    (hk : ∀ i j : Fin h, i < j → D (rest i) (rest j) v = 0)
    (hm : ∀ a ∈ weights D, degree σ a ≤ degree σ x)
    {L : Space h} (hl : L.Simple (fun i ↦ x (rest i))) :
    ∃ (f : V →ₗ[ℂ] L.V) (s : L.V →ₗ[ℂ] V), Map σ D (inflate (paired x) L) f ∧
      OnLevi (inflate (paired x) L) D s ∧ ∀ w, f (s w) = w := by
  obtain ⟨P,hp⟩ := projection D x
  have hv' := residual_top hv hk hl.dominant
  obtain ⟨w,hw,hw₀⟩ := simple_top hl
  obtain ⟨g,hg,eg⟩ := Compact.interpolate hd.rational (Space.inflate_rational hl.rational 0) hv' hn hw
  obtain ⟨t,ht,et⟩ := Compact.interpolate (Space.inflate_rational hl.rational 0) hd.rational hw hw₀ hv'
  let f := g.comp P
  let s := P.comp t
  have hf : OnLevi D (inflate (paired x) L) f := by
    constructor
    · intro i u
      simp [f,(hp.diagonal hd i u).1,inflate,paired]
    intro i j u
    dsimp [f]
    rw [hp.residual hd]
    exact hg ⟨(.inr i,.inr j),rfl⟩ _
  have hs : OnLevi (inflate (paired x) L) D s := by
    constructor
    · intro i u
      simp [s,inflate,paired,(hp.diagonal hd i _).2]
    intro i j u
    dsimp [s]
    rw [← hp.residual hd]
    exact congrArg P (ht ⟨(.inr i,.inr j),rfl⟩ u)
  refine ⟨f,s,map_of_radical hf ?_,hs,?_⟩
  · intro i j hij u
    simp [f,hp.radical hd hm i j hij]
  let R := LinearMap.ker (f.comp s - LinearMap.id)
  have hR (u : L.V) : u ∈ R ↔ f (s u) = u := by simp [R,sub_eq_zero]
  have hr : L.Stable R := by
    intro i j u hu
    rw [hR] at hu ⊢
    change f (s (inflate (paired x) L (rest i) (rest j) u)) = _
    rw [hs.remaining,hf.remaining,hu]
    rfl
  have hwR : w ∈ R := by
    rw [hR]
    have he := hp x v hv
    rw [if_pos rfl] at he
    simp [s,f,et,he,eg]
  exact fun u ↦ (hR u).mp (hl.mem_stable hr hw₀ hwR u)

/-- Each nonzero integral fibre has a quotient inflated from the
Levi and split upon restriction to the Levi. -/
theorem Integral.quotient [FiniteDimensional ℂ V] [Nontrivial V] (hd : Integral σ D)
    (p : ℕ) :
    ∃ (u : AllSlots q h → ℤ) (f : V →ₗ[ℂ] (residualSpace p u).V)
        (s : (residualSpace p u).V →ₗ[ℂ] V),
      Antitone (remaining p u) ∧ Map σ D (standard p σ u) f ∧
        OnLevi (standard p σ u) D s ∧ ∀ w, f (s w) = w := by
  obtain ⟨x,v,hv,hn,hk,hm⟩ := hd.extreme
  let u := x + offset p σ
  have he : remaining p u = fun i ↦ x (rest i) := by
    funext i
    simp [remaining,u,offset,rest]
  have ha : Antitone (remaining p u) := he.symm ▸ from_extreme hd hv hn hk
  have hl := residual_simple ha
  have hl' : (residualSpace p u).Simple (fun i ↦ x (rest i)) := he ▸ hl
  obtain ⟨f,s,hf,hs,hsf⟩ := split_extreme hd hv hn hk hm hl'
  have ht : raw p σ u = x := add_sub_cancel_right _ _
  exact ⟨u,f,s,ha,by rw [standard,ht]; exact hf,by rw [standard,ht]; exact hs,hsf⟩

end Fibre

end Upq.Aq.Pf.Isotropic
end
