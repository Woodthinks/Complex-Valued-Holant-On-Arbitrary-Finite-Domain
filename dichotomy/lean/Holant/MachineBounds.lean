import Holant.MachineWords
import Mathlib.Tactic.Ring

/-!
# Polynomial envelopes and bounded paths

The polynomial envelopes are the ones used by the machine model.
Composition, summation and multiplication construct larger envelopes
with explicit coefficients and exponents.
-/

set_option autoImplicit false

namespace Holant.Oracle

namespace Bound

def zero : Bound := ⟨0,0⟩
def const (c : ℕ) : Bound := ⟨c,0⟩
def size : Bound := ⟨1,1⟩
def plus (p q : Bound) : Bound := ⟨p.coeff+q.coeff,p.degree+q.degree⟩
def times (p q : Bound) : Bound := ⟨p.coeff*q.coeff,p.degree+q.degree⟩
def after (p q : Bound) : Bound :=
  ⟨p.coeff*(q.coeff+1)^p.degree,q.degree*p.degree⟩

variable {n m : ℕ}

@[simp] theorem eval_const (c n : ℕ) : (const c).eval n = c := by simp [eval,const]
@[simp] theorem eval_size (n : ℕ) : size.eval n = n+1 := by simp [eval,size]
theorem eval_mono (p : Bound) (h : m ≤ n) : p.eval m ≤ p.eval n :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)

theorem le_plus (p q : Bound) (n : ℕ) :
    p.eval n + q.eval n ≤ (p.plus q).eval n := by
  simp only [eval,plus,Nat.add_mul]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right _ _)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _)))

theorem le_left (p q : Bound) (n : ℕ) : p.eval n ≤ (p.plus q).eval n :=
  (Nat.le_add_right _ _).trans (le_plus p q n)

theorem le_right (p q : Bound) (n : ℕ) : q.eval n ≤ (p.plus q).eval n :=
  (Nat.le_add_left _ _).trans (le_plus p q n)

@[simp] theorem eval_times (p q : Bound) (n : ℕ) :
    (p.times q).eval n = p.eval n * q.eval n := by
  simp only [eval,times,pow_add]
  ring

theorem le_after (p q : Bound) (n : ℕ) :
    p.eval (q.eval n) ≤ (p.after q).eval n := by
  simp only [eval,after,pow_mul,Nat.mul_assoc,← mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add_left (Nat.pow_pos (Nat.succ_pos n)) _

theorem le_after_of_le (p q : Bound) (h : m ≤ q.eval n) : p.eval m ≤ (p.after q).eval n :=
  (p.eval_mono h).trans (p.le_after q n)

end Bound

/-- A bound uniform over all instances, measured using the size function n. -/
def PolyCost {X : Type} (n cost : X → ℕ) : Prop :=
  ∃ p : Bound, ∀ x, cost x ≤ p.eval (n x)

namespace PolyCost
variable {X : Type} {n f g : X → ℕ}

theorem const (n : X → ℕ) (a : ℕ) : PolyCost n (fun _ => a) :=
  ⟨.const a,fun _ => by simp⟩

theorem identity (n : X → ℕ) : PolyCost n n :=
  ⟨.size,fun _ => by simp⟩

theorem smaller (hf : PolyCost n f) (h : ∀ x, g x ≤ f x) : PolyCost n g := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p,fun x => (h x).trans (hp x)⟩

theorem add (hf : PolyCost n f) (hg : PolyCost n g) :
    PolyCost n (fun x => f x + g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p.plus q,fun x => (Nat.add_le_add (hp x) (hq x)).trans (p.le_plus q _)⟩

theorem mul (hf : PolyCost n f) (hg : PolyCost n g) :
    PolyCost n (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p.times q,fun x => by rw [Bound.eval_times]; exact Nat.mul_le_mul (hp x) (hq x)⟩

theorem trans (hf : PolyCost n f) (hg : PolyCost f g) : PolyCost n g := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨q.after p,fun x => (hq x).trans (q.le_after_of_le p (hp x))⟩

end PolyCost

namespace Program
variable {ε : Bool} {A : Answer} {P Q : Program ε} {s t u : Store} {k m n : ℕ}

def Exec (P : Program ε) (A : Answer) (s t : Store) (bound : ℕ) : Prop :=
  ∃ steps ≤ bound, P.Run A s t steps

theorem Run.exec (h : P.Run A s t k) : P.Exec A s t k := ⟨k,le_rfl,h⟩

theorem Exec.mono (h : P.Exec A s t k) (hle : k ≤ m) : P.Exec A s t m := by
  obtain ⟨l,hl,r⟩ := h
  exact ⟨l,hl.trans hle,r⟩

theorem Exec.seq (h : P.Exec A s t k) (f : Q.Exec A t u m) :
    (P.seq Q).Exec A s u (k+m) := by
  obtain ⟨a,ha,ra⟩ := h
  obtain ⟨b,hb,rb⟩ := f
  exact ⟨a+b,Nat.add_le_add ha hb,ra.seq rb⟩

theorem exec_branch (i : ℕ) (body : Option Bool → Program ε) {b : Option Bool}
    (hb : (s i).head? = b) (h : (body b).Exec A s t k) :
    (branch i body).Exec A s t (1+k) := by
  obtain ⟨a,ha,ra⟩ := h
  exact ⟨1+a,Nat.add_le_add_left ha _,run_branch i body hb ra⟩

theorem exec_loop (i : ℕ) (body : Bool → Program ε) {b : Bool}
    (hb : (s i).head? = some b) (first : (body b).Exec A s t k)
    (rest : (loop i body).Exec A t u m) : (loop i body).Exec A s u (1+(k+m)) := by
  obtain ⟨a,ha,ra⟩ := first
  obtain ⟨b,hb',rb⟩ := rest
  exact ⟨_,Nat.add_le_add_left (Nat.add_le_add ha hb') _,loop_more i body hb ra rb⟩

theorem Exec.within {x w : Word} (out : ℕ) (h : P.Exec A (Store.initial x) t k)
    (hw : t out = w) : (P.compile out).Within A x [] w k := by
  obtain ⟨m,hm,rm⟩ := h
  exact rm.within out hw hm

end Program

/-- All symbolic scratch stacks from index n onwards are available. -/
def Fresh (s : Store) (n : ℕ) : Prop := ∀ i, n ≤ i → s i = []

theorem Fresh.put {s : Store} {n i : ℕ} (hs : Fresh s n) (hi : i < n) (x : Word) :
    Fresh (s.put i x) n := by
  intro j hj
  rw [Store.away (by omega),hs j hj]

theorem Fresh.reserve {s : Store} {n : ℕ} (hs : Fresh s n) (x : Word) :
    Fresh (s.put n x) (n+1) :=
  Fresh.put (fun i hi => hs i (by omega)) (Nat.lt_succ_self _) x

theorem Fresh.succ {s : Store} {n : ℕ} (hs : Fresh s n) :
    Fresh s (n+1) := fun i hi => hs i (by omega)

theorem Fresh.get {s : Store} {n : ℕ} (hs : Fresh s n) : s n = [] := hs n le_rfl

theorem Fresh.restore {s : Store} {n : ℕ} (hs : Fresh s n) : s.put n [] = s := by
  rw [← hs.get,Store.same]

end Holant.Oracle

