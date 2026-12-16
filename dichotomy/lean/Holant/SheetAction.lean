import Holant.Bicommutant
import Holant.UnitaryDensity

/-! Independent sheet permutations and simultaneous matrix powers.
A table of counts of ordered input-output pairs determines the orbit of a
pair of words. The empty set of sheets is permitted. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Invariant

open Gauge Matrix

abbrev Word (A S D : Type) := S → A → D

variable {A S D : Type}

def shuffle (g : A → Equiv.Perm S) (x : Word A S D) : Word A S D :=
  fun s a => x (g a s) a

theorem shuffle_mul (g h : A → Equiv.Perm S) (x : Word A S D) :
    shuffle (g*h) x = shuffle h (shuffle g x) := rfl

theorem shuffle_one (x : Word A S D) : shuffle (1 : A → Equiv.Perm S) x = x := rfl

theorem shuffle_inv (g : A → Equiv.Perm S) (x : Word A S D) :
    shuffle g⁻¹ (shuffle g x) = x := by rw [← shuffle_mul,mul_inv_cancel,shuffle_one]

variable [Fintype A] [Fintype S] [DecidableEq A] [DecidableEq S] [DecidableEq D]

def sheet (D : Type) [DecidableEq D] (g : A → Equiv.Perm S) : M (Word A S D) :=
  Matrix.of fun x y => if shuffle g x = y then 1 else 0

omit [DecidableEq A] [DecidableEq S] in
theorem sheet_one : sheet D (1 : A → Equiv.Perm S) = 1 := by
  ext x y
  rfl

variable [Fintype D]

theorem sheet_left (g : A → Equiv.Perm S) (B : M (Word A S D)) (x y : Word A S D) :
    (sheet D g * B) x y = B (shuffle g x) y := by
  simp [Matrix.mul_apply,sheet,ite_mul]

theorem sheet_mul (g h : A → Equiv.Perm S) :
    sheet D (g*h) = sheet D g * sheet D h := by
  ext x y
  rw [sheet_left]
  rfl

theorem sheet_right (g : A → Equiv.Perm S) (B : M (Word A S D)) (x y : Word A S D) :
    (B * sheet D g) x (shuffle g y) = B x y := by
  have inj : Function.Injective (shuffle g (D := D)) :=
    (show Function.LeftInverse (shuffle g⁻¹) (shuffle g (D := D)) from shuffle_inv g).injective
  simp [Matrix.mul_apply,sheet,inj.eq_iff,mul_ite]

theorem invariant_of_comm (B : M (Word A S D)) (hB : ∀ g, B * sheet D g = sheet D g * B)
    (g : A → Equiv.Perm S) (x y : Word A S D) :
    B (shuffle g x) (shuffle g y) = B x y := by
  rw [← sheet_right g B x y,hB,sheet_left]

def counts (x y : Word A S D) : Entry A D →₀ ℕ :=
  ∑ s, ∑ a, Finsupp.single (a,x s a,y s a) 1

omit [Fintype D] [DecidableEq S] in
theorem counts_at (x y : Word A S D) (a : A) (i j : D) :
    counts x y (a,i,j) = Fintype.card {s // (x s a,y s a) = (i,j)} := by
  simp only [counts,Finsupp.finsetSum_apply,Finsupp.single_apply,Prod.mk.injEq,
    ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp [Fintype.card_subtype,← ite_and]

omit [Fintype D] [DecidableEq S] in
theorem count_orbit {x y z w : Word A S D} (h : counts x y = counts z w) :
    ∃ g : A → Equiv.Perm S, shuffle g z = x ∧ shuffle g w = y := by
  have eq (a : A) (v : D × D) :
      Fintype.card {s // (x s a,y s a) = v} = Fintype.card {s // (z s a,w s a) = v} := by
    rcases v with ⟨i,j⟩
    rw [← counts_at,h,counts_at]
  let f (a : A) (s : S) := (x s a,y s a)
  let k (a : A) (s : S) := (z s a,w s a)
  let e (a : A) (v : D × D) : {s // f a s = v} ≃ {s // k a s = v} :=
    Fintype.equivOfCardEq (eq a v)
  let g : A → Equiv.Perm S := fun a => Equiv.ofFiberEquiv (f := f a) (g := k a) (e a)
  have he (s : S) (a : A) : (z (g a s) a,w (g a s) a) = (x s a,y s a) :=
    Equiv.ofFiberEquiv_map (f := f a) (g := k a) (e a) s
  exact ⟨g,funext fun s => funext fun a => congrArg Prod.fst (he s a),
    funext fun s => funext fun a => congrArg Prod.snd (he s a)⟩

theorem count_determines (B : M (Word A S D)) (hB : ∀ g, B * sheet D g = sheet D g * B)
    {x y z w : Word A S D} (h : counts x y = counts z w) :
    B x y = B z w := by
  obtain ⟨g,rfl,rfl⟩ := count_orbit h
  exact invariant_of_comm _ hB g z w

end Holant.Invariant
