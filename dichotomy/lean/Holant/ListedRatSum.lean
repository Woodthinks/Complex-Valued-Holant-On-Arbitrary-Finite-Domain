import Holant.ListedRational
import Holant.ListFunction

/-! Rational sums over a polynomial list, with one common denominator. -/
set_option autoImplicit false
namespace Holant.Oracle
open Book
variable {X : Type} {enc : X → Word} {U : X → Type} [∀ x, Fintype (U x)]
  {a : ∀ x, Book (U x)}

theorem Book.denominator (h : Listable enc a) {f : ∀ x, U x → ℚ}
    (hf : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, U (r y)),
      Computes code (fun y => enc (r y)) → Read code (fun y => a (r y)) i →
      RatBits code (fun y => f (r y) (i y))) :
    Binary false (fun _ => True) enc (fun x => ∏ i, (f x i).den) := by
  let n := fun x => (a x).entries.length
  have p : Computes (atIndex enc n) (fun y => enc y.1) := Builds.base _ _
  have k := hf Sigma.fst _ p (at_slot (h.read Sigma.fst p) (fun y => y.2) (Unary.index enc n))
  exact (Binary.product (fun x i => (f x ((a x).order.symm i)).den) h.count k.den).cong
    fun x => (a x).order.symm.prod_comp (fun i => (f x i).den)

theorem Book.ratSum (h : Listable enc a) {f : ∀ x, U x → ℚ}
    (hf : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, U (r y)),
      Computes code (fun y => enc (r y)) → Read code (fun y => a (r y)) i →
      RatBits code (fun y => f (r y) (i y))) :
    RatBits enc (fun x => ∑ i, f x i) := by
  let d := fun x => ∏ i, (f x i).den
  have hd := Book.denominator h hf
  let w := fun x i => (f x i).num * (↑(d x / (f x i).den) : ℤ)
  have hw : Signed false (fun _ => True) enc (fun x => ∑ i, w x i) := by
    apply Book.sum h (f := w)
    intro Y c r i hr hi
    have g := hf r i hr hi
    exact g.num.mul (((hd.read r hr).div g.den).signed)
  apply RatBits.fraction hw hd.signed
  intro x
  change ((∑ i, w x i : ℤ) : ℚ) / (↑(↑(d x) : ℤ) : ℚ) = _
  have nz : d x ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => Rat.den_ne_zero _)
  rw [Int.cast_natCast,div_eq_iff (Nat.cast_ne_zero.mpr nz),Int.cast_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have dvd : (f x i).den ∣ d x := Finset.dvd_prod_of_mem (fun j => (f x j).den) (Finset.mem_univ i)
  have he : ((d x / (f x i).den : ℕ) : ℚ) * (f x i).den = d x := by
    exact_mod_cast Nat.div_mul_cancel dvd
  simp only [w,Int.cast_mul,Int.cast_natCast]
  calc
    _ = f x i * (((d x / (f x i).den : ℕ) : ℚ) * (f x i).den) := by
      rw [← mul_assoc,mul_right_comm (f x i),Rat.mul_den_eq_num]
    _ = _ := by rw [he]

end Holant.Oracle
