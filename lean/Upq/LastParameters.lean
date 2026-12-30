import Upq.ContractedDifference
import Upq.ContractedSign

/-! # The two scalar parameters of the last-row system -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Angular
open Space
variable {n d : ℕ} {L N : Space n} {M : Space (n+1)} {A : Order n}
variable {γ δ : Weight n} {x : Row} {D : Rows} {a b : ℤ} {t z : ℝ}

def Row.widthAt (x : Row) (a : ℤ) : ℝ := ↑(a+x.u)
def Row.heightAt (x : Row) (n d : ℕ) (a : ℤ) : ℝ := ↑((n:ℤ)+a+(x.v+1)-1) + d

theorem Row.width_cast (x : Row) (a : ℤ) :
    (x.widthAt a:ℂ) = (a:ℂ)+x.u := by simp [widthAt]

theorem Row.height_cast (x : Row) (n d : ℕ) (a : ℤ) :
    (x.heightAt n d a:ℂ) = (n:ℂ)+a+x.v+d := by
  rw [heightAt]
  push_cast
  ring

theorem Row.height_pos (x : Row) (d : ℕ) (h : 0 < (n:ℤ)+a+x.v) :
    0 < x.heightAt n d a := by
  have e : 0 < (((n:ℤ)+a+(x.v+1)-1:ℤ):ℝ) := by exact_mod_cast (show 0 < (n:ℤ)+a+(x.v+1)-1 by omega)
  exact add_pos_of_pos_of_nonneg e (by positivity)

namespace Space
variable (L)
def traceLift (d : ℕ) (b : ℤ) :=
  (↑(d+1:ℕ):ℂ) • ((L.power d).traceK b ∘ₗ L.frontPair d)

def excessColumn (d : ℕ) (b : ℤ) (v : ℝ) :=
  L.traceLift d b - (v:ℂ) • L.removePair d

theorem excess_apply (d : ℕ) (b : ℤ) (v : ℝ) (q : (L.carried (d+1)).V) :
    L.excessColumn d b v q = L.traceLift d b q - (v:ℂ) • L.removePair d q := rfl

end Space
end Upq.Angular
